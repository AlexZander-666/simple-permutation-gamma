"""Source labels, complete rank reading, and validation for the fixed test cases."""
from itertools import combinations
import subprocess
import sys
from pathlib import Path
sys.path.insert(0, str(Path(__file__).resolve().parent))
from first_check import forced, triples, desc, read, encode, simple, inverse, by_reversion, gamma, row
from collections import defaultdict,Counter
from hashlib import sha256

def labels(n):
    # Each slot subset is represented once, with increasing indices. No path multiplicity.
    groups=defaultdict(list)
    low=set(w for _,_,w in forced(n))
    if n%2==0:
        m=n//2
        for a in range(3):
            for A in combinations(range(m-1), a):
                for B in combinations(range(m-2),2-a):
                    groups[m+2-2*a].append((1,'21'*m,A,B))
    for w in triples(n):
        if w in low: continue
        k=desc(w)-2
        assert 0<=k<=n-5
        for a in range(k): groups[k+1].append((2,w,(a,),()))
        for b in range(n-5-k): groups[k+3].append((2,w,(),(b,)))
    return {e:sorted(g) for e,g in groups.items()}

def check(n,S):
    groups=labels(n)
    needed=[len(groups.get(i,())) for i in range(n)]
    data=subprocess.run([str(Path('enumerate4').resolve())],input=' '.join(map(str,[n]+needed))+'\n',
                        capture_output=True,text=True,check=True).stdout.splitlines()
    k,*counts=data.pop().split()
    assert k=='summary' and len(counts)==n
    counted={e:int(x) for e,x in enumerate(counts) if int(x)}
    assert counted==row(S,3)
    targets=defaultdict(list)
    for line in data:
        et,w=line.split()
        e=int(et)
        assert len(w)==n and desc(w)==e
        p=read(w)
        assert simple(p) and encode(p)==w and desc(p)==3 and desc(inverse(p))==e
        targets[e].append(w)
    assert set(targets)==set(groups)
    print('n',n,'total labels',sum(needed))
    fwd,back={},{}
    for e in sorted(groups):
        assert len(targets[e])==len(groups[e]) and sorted(set(targets[e]))==targets[e]
        for label,w in zip(groups[e],targets[e]):
            assert label not in fwd and w not in back
            fwd[label]=w
            back[w]=label
    assert len(fwd)==len(back)==sum(needed)
    digest=sha256()
    for label in sorted(fwd):
        w=fwd[label]
        assert back[w]==label
        digest.update((repr(label)+' '+w+'\n').encode('ascii'))
    print(' label->word sha256',digest.hexdigest())
    rem={}
    for e,v in sorted(counted.items()):
        c=Counter(z[0] for z in groups.get(e,()))
        z=v-c[1]-c[2]
        assert z>=0
        if z: rem[e]=z
        print(' e',e,'B3',v,'from1',c[1],'from2',c[2],'unused',z)
    g=gamma(n,S)
    assert rem=={j+3:x for (i,j),x in g.items() if i==3}
    print(' roundtrip OK, all words simple, no collision, reversion agrees')

if __name__=='__main__':
    for n,S in by_reversion(14):
        if n in (4,5,6,7,13,14): check(n,S)
