"""Gamma recursion in independent indeterminates p,y,z,x.
No use of any counts, reversion, simple permutation lists, or oracle.
The fourth coordinate is the power of the size variable x.
"""
from collections import defaultdict
from math import comb

class Poly(dict):
    def __add__(self,other):
        if isinstance(other,int): other=const(other)
        c=Poly(self)
        for k,v in other.items():
            if not v: continue
            c[k]=c.get(k,0)+v
            if not c[k]: del c[k]
        return c
    __radd__=__add__
    def __neg__(self): return Poly({k:-v for k,v in self.items()})
    def __sub__(self,other): return self+(-other)
    def __rsub__(self,other): return other+(-self)
    def __mul__(self,other):
        if isinstance(other,int): other=const(other)
        c=defaultdict(int)
        for (i,j,l,n),v in self.items():
            for (a,b,d,m),w in other.items():
                if n+m<=self.bound: c[i+a,j+b,l+d,n+m]+=v*w
        return Poly({k:v for k,v in c.items() if v})
    __rmul__=__mul__
    def __pow__(self,k):
        assert k>=0
        r=const(1)
        for _ in range(k): r*=self
        return r
    def deriv(self,idx):
        c=Poly()
        for key,v in self.items():
            k=list(key)
            if k[idx]:
                k[idx]-=1
                c[tuple(k)]=v*key[idx]
        return c
    def part(self,n):
        return Poly({k:v for k,v in self.items() if k[3]==n})
    def positive(self): return all(x>0 for x in self.values())
    def eval_gamma(self,n):
        C=defaultdict(int)
        for (i,j,l,d),v in self.part(n).items():
            assert 2*i+j+l==n-1
            for a in range(j+1):
                for b in range(l+1):
                    C[i+a+b,i+j-a+b]+=v*comb(j,a)*comb(l,b)
        return dict(sorted(C.items()))

def const(c=0): return Poly({(0,0,0,0):c}) if c else Poly()
def var(idx):
    k=[0]*4
    k[idx]=1
    return Poly({tuple(k):1})
p,y,z,x=map(var,range(4))

def linear(prev,n):
    # n is the source size. The full operator is divided by n+1.
    q=defaultdict(int)
    for (i,j,l,N),v in prev.items():
        assert N==n and n==1+2*i+j+l
        assert (i+1)*(i+1+j)>=n+2 and (i+1)*(i+1+l)>=n
        for a,b,c,h in [(0,0,1,(i+1)*(i+1+j)-n-2),
                        (0,1,0,(i+1)*(i+1+l)-n),
                        (1,-2,1,j*(j-1)),(1,-1,0,j*(2*n+3-j)),
                        (1,0,-1,l*(2*n+3-l)),(1,1,-2,l*(l-1))]:
            assert h>=0
            if h:
                assert min(i+a,j+b,l+c)>=0
                q[i+a,j+b,l+c,n+1]+=h*v
    assert all(v%(n+1)==0 for v in q.values())
    return Poly({k:v//(n+1) for k,v in q.items()})

def build(N,verbose=False):
    Poly.bound=N
    A=1+z*x+p*x**2
    E=4*p*x**2+2*p*z*x**3+p**2*x**4
    C=1-E
    K1=y*z+4*p+4*p*(y+z)*x+p*(2*z**2+y*z-4*p)*x**2
    K2=2*(z+y)+2*(4*p+y*z)*x+(2*p*z+y*z**2-2*p*y)*x**2
    # Peel off the constant term k of K. Check K - k C is nonnegative.
    for K in [K1,K2]:
        assert K.part(0).positive() and (K-K.part(0)*C).positive()
    initial=p*x**4*(y+4*p*x+p*z*x**2)
    S,B=Poly(),Poly()
    for n in range(4,N+1):
        P=S.deriv(0)
        T=S.deriv(1)+S.deriv(2)
        U=S.deriv(3)
        B=B+linear(S.part(n-1),n-1)
        Nume=(initial + p*x**4*(z+4*p*x+p*z*x**2)*U
              +p*x**2*(K1*P+K2*T)
              +p*A**2*(p*(z+y)*P**2+(y*z+4*p)*P*T+(z+y)*T**2))
        nxt=(B+Nume+(E+A**2*U)*(S-B)).part(n)
        assert nxt.positive() and (nxt-B.part(n)).positive()
        assert all(2*i+j+l==n-1 and (i+1)*(i+1+j)>=n+2 and (i+1)*(i+1+l)>=n
                   for (i,j,l,_) in nxt)
        S=S+nxt
        if verbose: print(n,len(nxt),sum(S.eval_gamma(n).values()))
    return S

if __name__=='__main__':
    f=build(14,True)
    for n in (6,13,14):
        print(n,sorted(((i,j),v) for (i,j,l,_),v in f.part(n).items()))
