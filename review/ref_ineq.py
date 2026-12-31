"""Referee: integer/exact checks of all inequalities (written from PROOF.md text only)."""
from math import comb, isqrt
from functools import lru_cache
import random, itertools
def rho(r,t):
    L=0
    while comb(L+r,r)<t+1: L+=1
    return L
def Wtab(r,N):
    W=[0,0]
    for t in range(1,N): W.append(W[-1]+rho(r,t))
    return W            # W[n]
def f(j):
    if j==0: return 1
    m=1
    while comb(m,2)<j: m+=1
    return m
kap=lambda m: 0 if m==1 else 1+comb(m-1,2)
# --- rho really is the sorted weight list
for r in range(1,5):
    w=sorted(sum(v) for v in itertools.product(range(7),repeat=r)); n=comb(6+r,r)
    assert w[:n]==[rho(r,t) for t in range(n)]
# --- 7.13, 4(a), 4(b), 4(c), 4(d)
for r in range(1,41):
    N=12*r+60; W=Wtab(r,N)
    for n in range(1,N): assert 2*r*W[n]<=n*(n-1)+2*r*(r-1)
    if r>=2:
        for m in range(4*r+1,N): assert 2*r*W[m]<=m*(m-1)
        for n in range(r+1,4*r):
            k=-(-n*(n+1)//(2*r)); m=n+1
            assert k>=2 and 1+W[m]-r<=k
            if n<=2*r: assert 1+2*(n-r)<=k and n-r<=r
            else:
                i=n-2*r;w=min(i,r);i2=i-w
                assert 0<=i2<=r-1 and 1+2*r+3*i2+w<=k
                j=3 if i2>0 else 2
                assert k-w>w+2*j, (r,n)
                assert 2+2*r+i2+w>m
# --- N,H
for g in range(2,60):
    for k in range(1,400):
        m=1
        while comb(m+1,2)<=g*k: m+=1
        if k==1: assert m<=g+1
        elif k==2: assert 2*m<=g+5
        else: assert m<=k+g
        # Case U c>=2 : Prop 5 / Prop 6 ranges
        if g+1<m<=2*g: assert k>=2*(m-g-1)+1
for g in range(2,25):
    for c in range(2,g+1):
        r=g+1-c; assert (c-1)*r>=g-1; W=Wtab(r,200)
        for m in range(max(2*g,c),190):
            a,b=divmod(m,c); assert g*((c-b)*W[a]+b*W[a+1]+c-1)<=comb(m,2)
print("Section 1,3,4 inequalities OK")
# --- U_g : definition (DP) vs explicit formula vs E1
def Udef(g,K):
    F=[f(j) for j in range(K+1)]
    M=[0]+[-10**9]*K
    for _ in range(g): M=[max(M[k-a]+F[a] for a in range(k+1)) for k in range(K+1)]
    # not all equal: DP with first coordinate a, flag
    U=[-1]*(K+1)
    for a in range(K+1):
        st={0:[-10**9]*(K+1),1:[-10**9]*(K+1)}; st[0][a]=F[a]
        for _ in range(g-1):
            n0=[-10**9]*(K+1);n1=[-10**9]*(K+1)
            for s in range(K+1):
                if s>=a: n0[s]=st[0][s-a]+F[a]
                n1[s]=max([st[1][s-b]+F[b] for b in range(s+1)]+[st[0][s-b]+F[b] for b in range(s+1) if b!=a])
            st={0:n0,1:n1}
        for s in range(K+1): U[s]=max(U[s],st[1][s])
    return M,U
def Uexp(g,k):
    if k<g: return g+k
    j=2
    while not (g*(1+comb(j-1,2))<=k<g*(1+comb(j,2))): j+=1
    b=g*(1+comb(j-1,2))
    return g*j+(k-b)//(j-1)-(1 if j>=3 and k==b else 0)
for g,K in ((2,60),(3,48),(4,40),(5,36),(6,30)):
    M,U=Udef(g,K)
    for k in range(1,K+1):
        assert U[k]==Uexp(g,k),(g,k,U[k],Uexp(g,k))
        assert 2*M[k]-3*g<=0 or (2*M[k]-3*g)**2<=g*g+8*g*k
        assert M[k]<=g+k
        m=1
        while comb(m+1,2)<=g*k: m+=1
        assert U[k]>=m      # consistency Thm1 vs Thm2
print("U_g explicit formula OK")
# --- 18 g^3 : exact lower bounds vs U
W2=Wtab(2,30000)
import bisect
for g in range(2,13):
    lo=18*g**3; bad2=bad1=0; mn2=mn1=10**9
    for k in list(range(1,min(3*lo,60000)))+[random.randrange(lo,40*lo) for _ in range(300)]:
        U=Uexp(g,k) if k<3000 else None
        if U is None:
            j=isqrt(2*k//g)-1; j=max(j,2)
            while g*(1+comb(j,2))<=k: j+=1
            while g*(1+comb(j-1,2))>k: j-=1
            b=g*(1+comb(j-1,2)); U=g*j+(k-b)//(j-1)-(1 if k==b and j>=3 else 0)
        m2=bisect.bisect_right(W2,k)-1 if k<W2[-1] else 10**9
        E=g*(g+1)//2
        if k>=E:
            q=(k-E)//(g+1); mm=(1+isqrt(1+8*q))//2
            assert comb(mm,2)<=q<comb(mm+1,2); m1=(g+1)*mm
        else: m1=0
        if m2<U: bad2=max(bad2,k)
        if m1<U: bad1=max(bad1,k)
        if k>=lo: mn2=min(mn2,m2-U); mn1=min(mn1,m1-U); assert m2>=U and m1>=U
    print("g",g,"18g^3",lo,"last k where r>=2 bound < U:",bad2," r=1,q>g bound < U:",bad1," min margins",mn2,mn1)
