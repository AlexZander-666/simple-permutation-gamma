"""Exact calculation of fixed source levels of the card. No external packages."""
from math import comb
from collections import defaultdict
from functools import lru_cache

# Polynomials in Y,Z. Monomial (a,b) has weight Y^a Z^b.
one={(0,0):1}
def add(p,q):
    r=p.copy()
    for m,c in q.items():
        v=r.get(m,0)+c
        if v: r[m]=v
        elif m in r: del r[m]
    return r
def mul(p,q):
    if p==one: return q
    if q==one: return p
    r=defaultdict(int)
    for (i,j),x in p.items():
        for (a,b),y in q.items(): r[i+a,j+b]+=x*y
    return {m:c for m,c in r.items() if c}
def neg(p): return {m:-c for m,c in p.items()}
def shift(p,i=0,j=0):
    assert all(a+i>=0 and b+j>=0 for a,b in p)
    return {(a+i,b+j):c for (a,b),c in p.items()}
def trydivide(p,d):
    # Top-term polynomial long division in graded lex order.
    if not p: return {}
    lead=lambda v:(sum(v),v[0])
    i,j=max(d,key=lead)
    v=d[i,j]
    s=p.copy()
    q={}
    while s:
        a,b=max(s,key=lead)
        if a<i or b<j or s[a,b]%v: return None
        h=s[a,b]//v
        q[a-i,b-j]=h
        for (x,y),k in d.items():
            m=a-i+x,b-j+y
            s[m]=s.get(m,0)-k*h
            if not s[m]: del s[m]
    return q
@lru_cache(None)
def R(k):
    return {(a,b):comb(k,a+b) for a in range(1,k) for b in range(1,k+1-a)}
@lru_cache(None)
def D(k): return add(one,neg(R(k)))
def common(p,a,b):
    for k,e in b.items():
        for _ in range(e-a.get(k,0)): p=mul(p,D(k))
    return p

class Rat:
    def __init__(self,p,d=None):
        self.p=p if isinstance(p,dict) else ({(0,0):p} if p else {})
        self.d=dict(d or {}) if self.p else {}
    def simplify(self):
        for k in list(self.d):
            while self.d.get(k,0):
                q=trydivide(self.p,D(k))
                if q is None: break
                self.p=q
                self.d[k]-=1
                if not self.d[k]: del self.d[k]
        return self
    def __add__(self,other):
        if isinstance(other,int): other=Rat(other)
        d=self.d.copy()
        for k,v in other.d.items(): d[k]=max(d.get(k,0),v)
        return Rat(add(common(self.p,self.d,d),common(other.p,other.d,d)),d)
    __radd__=__add__
    def __neg__(self): return Rat(neg(self.p),self.d)
    def __sub__(self,o): return self+(-o)
    def __rsub__(self,o): return (-self)+o
    def __mul__(self,o):
        if isinstance(o,int): o=Rat(o)
        d=self.d.copy()
        for k,v in o.d.items(): d[k]=d.get(k,0)+v
        return Rat(mul(self.p,o.p),d)
    __rmul__=__mul__
    def __pow__(self,e):
        assert e>=0
        v=Rat(1)
        for _ in range(e): v=v*self
        return v
    def move(self,i,j): return Rat(shift(self.p,i,j),self.d)
Y=Rat({(1,0):1})
Z=Rat({(0,1):1})
def seriesprod(a,b,n):
    return [sum((a[i]*b[k-i] for i in range(k+1)),Rat(0)) for k in range(n+1)]
def seriesinv(a,k,n):
    # a[0]=D(k) as a polynomial
    assert a[0].p==D(k) and not a[0].d
    c=[Rat(one,{k:1})]
    for j in range(1,n+1):
        c.append((-c[0]*sum(a[i]*c[j-i] for i in range(1,j+1))).simplify())
    return c
def tilted(p,n):
    # [s^n] p(Y+sZ,Z+sY)
    r=defaultdict(int)
    for (a,b),x in p.items():
        for k in range(max(0,n-b), min(n,a)+1):
            r[a+n-2*k,b+2*k-n]+=x*comb(a,k)*comb(b,n-k)
    return Rat({m:v for m,v in r.items() if v})
def tilt(v,n):
    t=[tilted(v.p,i) for i in range(n+1)]
    for k,e in v.d.items():
        c=seriesinv([tilted(D(k),i) for i in range(n+1)],k,n)
        for _ in range(e): t=seriesprod(t,c,n)
    return t[n].simplify()

def levels(N):
    # h[0]=0, Q[0]=0. D_r(h) at s^0 has constant coefficient 1 in Y,Z.
    h=[Rat(0)]*(N+1)
    Q=[Rat(0)]
    G={}
    for i in range(1,N+1):
        val=Rat(0)
        for r in range(2,i+2):
            m=i+1-r
            hp=[Rat(1)]+[Rat(0)]*m
            den=[Rat(D(r))]+[Rat(0)]*m
            for k in range(1,min(m,r)+1):
                hp=seriesprod(hp,h,m)
                c=comb(r,k)*Z*(1+Y)**(r-k)*(Z-Y)**(k-1)
                for j in range(k,m+1): den[j]=den[j]+c*hp[j]
            reciprocal=seriesinv(den,r,m)
            val=val+(1+Z)**(r-2)*(reciprocal[m]+sum(Z*h[j]*reciprocal[m-j] for j in range(1,m+1)))
        Q.append(val.simplify())
        h[i]=((1+Z)*(Q[i]-Q[i-1])-int(i==1)).move(0,-1).simplify()
        L=(Q[i]-1).move(0,-1)+(-1)**i*(Y**i)
        for j in range(1,i):
            L=L-tilt(G[j],i-j).move(j,j)
        G[i]=L.move(-i,-i).simplify()
        yield i,G[i]

def peel(p,k,limit=None):
    # P/D_k=A+T/D_k. All terms above deg(P) arise by positive multiplication.
    q=p.copy()
    A={}
    lim=limit if limit is not None else max(map(sum,p),default=0)
    for n in range(lim+1):
        row={m:c for m,c in q.items() if sum(m)==n}
        A.update(row)
        q=add(q,neg(mul(row,D(k))))
    assert add(mul(A,D(k)),q)==p
    return A,q

def audit(i,g):
    p=g.p
    print('level',i,'den',dict(sorted(g.d.items())),'num terms',len(p),'maxdeg',max(map(sum,p)),'num negatives',sum(c<0 for c in p.values()))
    if i<=2: print('num',sorted(p.items()))
    if i+1 not in g.d: return
    A,q=peel(p,i+1)
    bad=sorted(((m,x) for m,x in A.items() if x<0),key=lambda item:sum(item[0]))
    print('divided by D_max, negatives',len(bad),'first',bad[:8], 'tail negatives', sum(c<0 for c in q.values()))
if __name__=='__main__':
    for i,g in levels(3): audit(i,g)
