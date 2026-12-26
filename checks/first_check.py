"""Independent word and inverse-series checks for the fixed card. Python 3, integers."""
from collections import Counter
from math import comb, factorial
from itertools import permutations
from pathlib import Path

def desc(p):
    return sum(x > y for x, y in zip(p, p[1:]))

def simple(p):
    n = len(p)
    for i in range(n):
        a = b = p[i]
        for j in range(i+1,n):
            if p[j] < a: a = p[j]
            if p[j] > b: b = p[j]
            if b-a == j-i and j-i < n-1: return False
    return True

def read(w):
    return tuple(sorted(range(1,len(w)+1), key=lambda v:w[v-1]))

def encode(p):
    r = 1
    w = [''] * len(p)
    for i, v in enumerate(p):
        if i and p[i-1] > v: r += 1
        w[v-1] = str(r)
    return ''.join(w)

def inverse(p):
    return tuple(p.index(i)+1 for i in range(1,len(p)+1))

def triples(n):
    def visit(w):
        if len(w) == n:
            p = read(w)
            if desc(p)==2 and simple(p):
                assert encode(p)==w and desc(w)==desc(inverse(p))
                yield w
        else:
            for c in '123':
                if not w.endswith(c): yield from visit(w+c)
    yield from visit('')

def forced(n):
    if n%2: return
    m=n//2
    for name, mid, tail, cost, u in [('A','2312','31',m-1,m-1),('B','321321','21',m-2,m+1)]:
        for a in range(cost):
            w='21'*a+mid+tail*(cost-1-a)
            p=read(w)
            assert len(p)==n and desc(p)==2 and desc(inverse(p))==desc(w)==u
            assert simple(p) and encode(p)==w
            h=w.index('3')
            assert ('A' if h%2 else 'B',h//2)==(name,a)
            yield name,a,w

def addto(c,a,m=1):
    for k,x in a.items(): c[k]+=x*m

def mul(a,b):
    c=Counter()
    for (i,j),x in a.items():
        for (r,s),y in b.items():
            c[i+r,j+s]+=x*y
    return c

def all_perms(n):
    # Multiset formula for matrices with n unlabeled points on a nonempty grid.
    A=Counter()
    for a in range(n):
        for b in range(n):
            c=sum((-1)**(i+j)*comb(n+1,i)*comb(n+1,j)*
                  comb((a-i+1)*(b-j+1)+n-1,n) for i in range(a+1) for j in range(b+1))
            if c: A[a,b]=c
    assert sum(A.values())==factorial(n)
    return A

def by_reversion(N):
    # H(F(x))=x. powF[k,n]=[x^n] F^k.  Avoid any dependence on simple-word counts.
    A,H,powF={},{},{}
    for n in range(1,N+1):
        A[n]=all_perms(n)
        powF[1,n]=A[n]
        for k in range(2,n+1):
            c=Counter()
            for j in range(k-1,n):
                addto(c,mul(powF[k-1,j],A[n-j]))
            powF[k,n]=c
        h=Counter({(0,0):int(n==1)})
        for k in range(1,n):
            addto(h,mul(H[k],powF[k,n]),-1)
        H[n]={k:x for k,x in h.items() if x}
        if n<=3:
            S={1:Counter({(0,0):1}),2:Counter({(0,0):1,(1,1):1}),3:Counter()}[n]
        else:
            S=Counter({(0,0):(-1)**(n-1),(n-1,n-1):(-1)**(n-1)})
            addto(S,H[n],-1)
            S=Counter({k:v for k,v in S.items() if v})
        if n<=7:
            direct=Counter()
            full=Counter()
            for p in permutations(range(1,n+1)):
                k=desc(p),desc(inverse(p))
                full[k]+=1
                if simple(p): direct[k]+=1
            assert direct==S and full==A[n]
        yield n,S

def basis(n,i,j):
    l=n-1-2*i-j
    assert min(i,j,l)>=0
    return {(i+a+b,i+j-a+b):comb(j,a)*comb(l,b)
            for a in range(j+1) for b in range(l+1)}

def gamma(n,S):
    r=S.copy()
    g={}
    for i in range((n-1)//2+1):
        for j in range(n-2*i):
            x=r[i,i+j]
            if x:
                g[i,j]=x
                addto(r,basis(n,i,j),-x)
    assert not any(r.values())
    c=Counter()
    for (i,j),v in g.items(): addto(c,basis(n,i,j),v)
    assert c==S
    return g

def row(S,d):
    return dict(sorted((b,x) for (a,b),x in S.items() if a==d and x))

if __name__=='__main__':
    for n,S in by_reversion(14):
        g=gamma(n,S)
        assert all(x>0 for x in g.values())
        print('n',n,'simple',sum(S.values()),'nonzero gamma',len(g),'full substitution OK')
        if n<4: continue
        marked=list(forced(n))
        assert len(set(w for _,_,w in marked))==len(marked)
        if n not in (4,5,6,13,14): continue
        words=list(triples(n))
        assert len(set(words))==len(words)
        use={w:(name,a) for name,a,w in marked}
        assert set(use)<=set(words)
        B2=Counter(map(desc,words))
        assert B2==row(S,2)
        left=Counter(desc(w) for w in words if w not in use)
        assert left=={2+j:c for (i,j),c in g.items() if i==2}
        if n==6: assert left=={2:5,3:14}
        print(' B2',row(S,2),'charged',dict(sorted(Counter(map(desc,use)).items())),'unused',dict(sorted(left.items())))
        for w,(name,a) in use.items(): print(' ',name,a,w,desc(w),*read(w))
        print(' B3',row(S,3))
        print(' gamma',sorted(g.items()))
