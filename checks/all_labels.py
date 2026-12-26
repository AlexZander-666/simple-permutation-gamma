"""Rank/unrank the entire marked partition. Runtime is factorial in n.
Integers within tuples allow more than 9 runs. No count oracle is used.
"""
from collections import Counter, defaultdict
from hashlib import sha256
from itertools import combinations, permutations
from math import factorial
import sys

def legal_permutation(p):
    """Literal inverse-image check for every nontrivial proper interval of values."""
    n=len(p)
    pos=[0]*n
    for i,a in enumerate(p): pos[a-1]=i
    for lo in range(n-1):
        first=last=pos[lo]
        for hi in range(lo+1,n):
            if pos[hi]<first: first=pos[hi]
            if pos[hi]>last: last=pos[hi]
            if last-first==hi-lo<n-1: return False
    return True

def runs(p):
    w=[0]*len(p)
    label=1
    for i,v in enumerate(p):
        if i and p[i-1]>v: label+=1
        w[v-1]=label
    return tuple(w)

def desc(w):
    return sum(a>b for a,b in zip(w,w[1:]))

def grouped(n):
    W=defaultdict(list)
    for p in permutations(range(1,n+1)):
        if not legal_permutation(p): continue
        w=runs(p)
        d=max(w)-1
        e=desc(w)
        assert d==desc(p)
        assert e==desc(tuple(p.index(i) for i in range(1,n+1)))
        assert tuple(sorted(range(1,n+1),key=lambda i:w[i-1]))==p
        assert (d+1)*(e+1)>=n+2 and (d+1)*(n-e)>=n
        assert w[0]!=1 and w[-1]!=d+1 and all(a!=b for a,b in zip(w,w[1:]))
        W[d,e].append(w)
    for key in W:
        W[key].sort()
        assert len(W[key])==len(set(W[key]))
    return W

def onelabel(n,label):
    i,w,A,B=label
    assert i==1 and w==(2,1)*(n//2) and len(A)+len(B)==1
    if A:
        a=A[0]
        return (2,1)*a+(2,3,1,2)+(3,1)*(n//2-2-a)
    b=B[0]
    return (2,1)*b+(3,2,1,3,2,1)+(2,1)*(n//2-3-b)

def unmark_first(n,w):
    h=w.index(3)
    a=h//2
    return (1,(2,1)*(n//2),(a,) if h%2 else (),() if h%2 else (a,))

def all_levels(n):
    assert n>=4
    W=grouped(n)
    due=defaultdict(list)
    table,reverse={},{}
    counts=Counter()
    raw=Counter({(d,e):len(v) for (d,e),v in W.items()})
    def bind(label,w):
        i,u,A,B=label
        assert w not in reverse and label not in table
        assert max(w)-1==i+len(A)+len(B) and desc(w)==desc(u)-len(A)+len(B)
        table[label]=w
        reverse[w]=label
    for d in range(n):
        for e in range(n):
            cell=W.get((d,e),[])
            labels=sorted(due.pop((d,e),()))
            assert len(labels)<=len(cell),(n,d,e,len(labels),len(cell))
            if d==2:
                used=set()
                for label in labels:
                    w=onelabel(n,label)
                    assert w in cell and unmark_first(n,w)==label
                    used.add(w)
                    bind(label,w)
                free=[w for w in cell if w not in used]
            else:
                for r,label in enumerate(labels): bind(label,cell[r])
                free=cell[len(labels):]
            if not free: continue
            j=e-d
            l=n-1-d-e
            assert min(j,l)>=0 and d>0
            counts[d,j]+=len(free)
            for w in free:
                bind((d,w,(),()),w)
                for a in range(j+1):
                    for b in range(l+1):
                        if not a+b: continue
                        for A in combinations(range(j),a):
                            for B in combinations(range(l),b):
                                due[d+a+b,e-a+b].append((d,w,A,B))
    assert not due
    assert len(table)==len(reverse)==sum(raw.values())
    assert set(reverse)=={w for cell in W.values() for w in cell}
    digest=sha256()
    for w in sorted(reverse):
        i,u,A,B=reverse[w]
        assert table[i,u,A,B]==w
        assert reverse[u]==(i,u,(),())
        digest.update((repr(w)+' '+repr((i,u,A,B))+'\n').encode('ascii'))
    return raw,counts,digest.hexdigest()

if __name__=='__main__':
    for n in (map(int,sys.argv[1:]) if len(sys.argv)>1 else range(4,10)):
        raw,g,h=all_levels(n)
        print(n,'tested',factorial(n),'simple',sum(raw.values()),'roots',sum(g.values()),
              'gamma',sorted(g.items()),'mapping_sha256',h)
