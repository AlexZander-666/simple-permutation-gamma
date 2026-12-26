"""Cross-check independent finite constructions. Does not prove positivity by sampling."""
import sys
from pathlib import Path
sys.path.insert(0,str(Path(__file__).resolve().parent))
from first_check import by_reversion, gamma, simple, desc, read, inverse
from all_labels import all_levels
from positive import build
from rational import levels, D, mul, add, neg, peel

def compare(N=14):
    assert __debug__, 'enable assertions for verification'
    f=build(N)
    assert dict(f.part(3))=={}
    for n,S in by_reversion(N):
        g=gamma(n,S)
        if n<4:
            assert g==({(0,0):1} if n<3 else {})
            print(n,'base ok')
            continue
        from_rec={(i,j):c for (i,j,l,_),c in f.part(n).items() if 2*i+j+l==n-1}
        assert g==from_rec and f.eval_gamma(n)==dict(S)
        if n<=9:
            direct,root,_=all_levels(n)
            assert dict(direct)==dict(S) and dict(root)==g
        print(n,'raw permutations and all labels' if n<=9 else 'two polynomial routes',
              'ok, terms',len(g),'count',sum(S.values()))
    for i,h in levels(5):
        a,t=peel(h.p,i+1)
        assert all(c>0 for c in (*a.values(),*t.values()))
        assert add(mul(a,D(i+1)),t)==h.p and h.d[i+1]==1
        c={(j,l):v for (u,j,l,n),v in f.items() if u==i}
        for k,e in h.d.items():
            for _ in range(e): c=mul(c,D(k))
        assert not {m:v for m,v in add(c,neg(h.p)).items() if sum(m)<=N-1-2*i}
        print('fixed level',i,'factorization and common truncation ok')
    # Reversion and raw labels are deliberately separated from the recurrence.
    pi=read('2121')
    assert pi==(2,4,1,3) and simple(pi)
    assert (desc(pi)+1)*(desc(inverse(pi))+1)==len(pi)+2
    assert (desc(pi)+1)*(len(pi)-desc(inverse(pi)))==len(pi)
    other=read('1212')
    assert other==(1,3,2,4) and not simple(other)
    assert (desc(other)+1)*(desc(inverse(other))+1)-len(other)-2==-2
    # A sign error in a boundary term changes the original raw coefficient.
    for i,j,l,n in [(1,1,0,4),(2,0,1,6),(3,4,3,14)]:
        altered=f.copy()
        altered[i,j,l,n]+=1
        part=type(f)(altered).eval_gamma(n)
        assert part!=f.eval_gamma(n)
    print('PASS tight endpoints, invalid weakened case, perturbed coefficient controls')

if __name__=='__main__': compare()
