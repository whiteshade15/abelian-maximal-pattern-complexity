#!/usr/bin/env python3
"""Checks for PROOF.md. Usage: python3 check.py   (seed fixed, about a minute)
1. arithmetic inequalities of the counting steps, exact integers, on ranges;
2. explicit construction of the pattern S in random words (sparse and clustered
   perturbations of random periodic words), counting Parikh vectors really seen."""
import random
from math import comb
from fractions import Fraction as F
from itertools import product
random.seed(20261231)

# ---------- 1. arithmetic
def W(r,n):              # sum_{t=1}^{n-1} rho_r(t)
    s=0;L=0
    for t in range(1,n):
        while comb(L+r,r)<t+1: L+=1
        s+=L
    return s
def need(g,m): return -(-m*(m-1)//(2*g))      # least k with C(m,2)<=g k
def arithmetic():
    for g in range(2,60):
        for m in range(1,6*g+20):
            k=need(g,m)
            assert k>=m-g                                # case A
            if m>g+1: assert k>=3
            if g+1<=m<=2*g: assert k>=2*(m-g-1)+1        # case B, c>=2
        for r in range(1,g): assert (g-r)*r>=g-1
        for m in range(1,4*g+9):                         # k=2
            if m*(m-1)<=4*g: assert m<=3+(g-1+1)//2
    # case B, c=1: groups r_1..r_h with sum g
    def parts(n,mx=None):
        mx=mx or n
        if n==0: yield (); return
        for a in range(min(n,mx),0,-1):
            for q in parts(n-a,a): yield (a,)+q
    tot=0
    for g in range(2,13):
        for R in parts(g):
            h=len(R)
            for m in range(g+h,5*g+12):
                n=m-h; q=[n*r//g for r in R]; rem=n-sum(q)
                fr=sorted(range(h),key=lambda i:-(n*R[i]%g))
                for i in fr[:rem]: q[i]+=1
                assert all(q[i]>=R[i] for i in range(h))
                cost=1+sum(W(R[i],1+q[i])-R[i] for i in range(h))
                assert cost<=need(g,m),(g,R,m,cost); tot+=1
    # case B, c>=2, m>=2g
    for g in range(2,40):
        for c in range(2,g+1):
            r=g+1-c
            for m in range(2*g,6*g+20):
                a,b=divmod(m,c)
                assert (c-b)*W(r,a)+b*W(r,a+1)+c-1<=need(g,m)
    print("arithmetic ok, c=1 cases:",tot)

# ---------- 2. words
class Word:
    """gamma periodic, perturbed near sparse centres. blobs: finite dict offset->letter."""
    def __init__(s,gam,blobs,N=700):
        s.g=gam;s.T=len(gam);s.p={};s.occ={}
        pos=1000*s.T
        for i in range(N):
            b=blobs[i%len(blobs)]
            for o,a in b.items():
                s.p[pos+o]=a; s.occ.setdefault((i%len(blobs),o),[]).append(pos+o)
            pos=(pos*3//s.T)*s.T            # residue of the centres is 0
    def __call__(s,n): return s.p.get(n,s.g[n%s.T])
def parikh(w,z,S,l):
    v=[0]*l
    for q in S: v[w(z+q)]+=1
    return tuple(v)
def structure(gam,blobs,l):
    T=len(gam); A=[{gam[t]} for t in range(T)]; src={}
    for i,b in enumerate(blobs):
        for o,a in b.items():
            t=o%T
            if a!=gam[t]: A[t].add(a); src.setdefault((t,a),[]).append((i,o))
    par=list(range(l))
    def f(x):
        while par[x]!=x:x=par[x]
        return x
    edges=[]
    for (t,a) in sorted(src):
        if f(a)!=f(gam[t]): par[f(a)]=f(gam[t]); edges.append((t,a))
    return A,src,edges,f
def far(w,key,after,used):
    for Z in w.occ[key]:
        if Z>after and Z not in used: used.add(Z); return Z
    raise RuntimeError
def test_c2(w,l,n):
    """k=2n+1, claims >= l+n vectors (c>=2)."""
    T=w.T; A,src,E,f=structure(w.g,BL,l)
    blocks={}
    for t in range(T): blocks.setdefault(f(w.g[t]),t)
    c=len(blocks); 
    if c<2: return None
    # leftmost element of a blob is preferred: everything to its left is gamma
    used=set(); S=[0]; rows=[]
    top=10**4*T
    for (t,a) in E:
        key=src[(t,a)][0]; Z=far(w,key,top,used); rows.append(Z); top=Z
    pairs=[(h,e) for h in blocks for e in E if f(e[1])!=h][:n]
    assert len(pairs)==n
    for h,(t,a) in pairs:
        z=(top*2//T)*T+blocks[h]+T*random.randrange(1,50)
        while any(w(z+q)!=w.g[(z+q)%T] for q in S) or min(abs(z-x) for x in w.p)<1000: z+=T
        rows.append(z); key=src[(t,a)][0]
        Z=far(w,key,z*4,used); q=Z-z; S.append(q); top=max(top,z,q)
    while len(S)<2*n+1:
        q=(top*2//T)*T
        while any(w(z+q)!=w.g[(z+q)%T] for z in rows): q+=T
        S.append(q); top=q
    for t in range(T):
        z=(top*2//T)*T+t
        while any(w(z+q)!=w.g[(z+q)%T] for q in S): z+=T
        rows.append(z)
    vec={parikh(w,z,S,l) for z in rows}
    assert len(set(S))==2*n+1
    assert len(vec)>=l+n,(w.g,BL,l,n,len(vec))
    return len(vec)-l-n

def test_c1(gam,blobs,l,n):
    """Section 4 (c),(d): T>=2, c=1, r=l-1, r+1<=n<4r; k=ceil(n(n+1)/2r) columns, claims >= n+1 vectors."""
    w=Word(gam,blobs); T=w.T; A,src,E,f=structure(gam,blobs,l); r=l-1
    assert len(E)==r and T>=2
    k=-(-n*(n+1)//(2*r)); used=set(); S=[0]; rows=[]; st=[10**4*T]
    key=lambda e: src[e][0]
    def new(t):
        z=(st[0]*2//T)*T+t
        while any(w(z+q)!=gam[(z+q)%T] for q in S) or min(abs(z-x) for x in w.p)<1000: z+=T
        rows.append(z); st[0]=max(st[0],z); return z
    def hit(z,e):
        Z=far(w,key(e),z*4,used); S.append(Z-z); st[0]=max(st[0],Z-z)
    for e in E:
        Z=far(w,key(e),st[0],used); rows.append(Z); st[0]=Z
    if n<=2*r: plan=[(e[0],e,2) for e in E[:n-r]]
    else:
        i=n-2*r; ww=min(i,r); j=i-ww
        te=lambda e: next(t for t in range(T) if gam[t]!=gam[e[0]])
        plan=[(e[0],e,2) for e in E]+[(e[0],e,3) for e in E[:j]]+[(te(e),e,1) for e in E[:ww]]
    for t,e,h in plan:
        z=new(t)
        for _ in range(h): hit(z,e)
    assert len(S)<=k,(n,r,len(S),k)
    while len(S)<k:
        q=(st[0]*2//T)*T
        while any(w(z+q)!=gam[(z+q)%T] for z in rows): q+=T
        S.append(q); st[0]=q
    for t in range(T): new(t)
    assert len(set(S))==k
    v=len({parikh(w,z,S,l) for z in rows}); assert v>=n+1,(gam,blobs,l,n,v)
    return v-n-1
# ---------- 3. the word varpi_g and U_g
def ff_(j):
    if j==0: return 1
    m=1
    while comb(m,2)<j: m+=1
    return m
def U_def(g,k):
    best=0
    def go(i,left,mx,cur):
        if i==g:
            if left==0 and len(set(cur))>1: yield sum(ff_(x) for x in cur)
            return
        for a in range(min(left,mx),-1,-1): yield from go(i+1,left-a,a,cur+[a])
    return max(go(0,k,k,[]))
def U_formula(g,k):
    if k<g: return g+k
    j=2
    while k>=g*(1+comb(j,2)): j+=1
    b=g*(1+comb(j-1,2))
    return g*j+(k-b)//(j-1)-(1 if j>=3 and k==b else 0)
def varpi_count(g,S,P):
    """distinct vectors of varpi_g on S (elements of E: powers of 3)"""
    pw=[3**j for j in range(P)]; seen=set()
    def x(n): 
        while n%3==0 and n: n//=3
        return n==1
    cand=set()
    for s in S:
        for p in pw:
            z=g*p-s
            if z>=0: cand.add(z)
    top=g*3**(P+2)
    cand|={top*2+i for i in range(g)}|set(range(g))
    for z in cand:
        v=[0]*(g+1)
        for q in S:
            n=z+q
            if n%g: v[n%g+1]+=1
            else: v[1 if n and x(n//g) else 0]+=1
        seen.add(tuple(v))
    return len(seen)
def test_varpi():
    for g in (2,3,4):
        for k in range(1,60 if g==2 else 34 if g==3 else 26): assert U_def(g,k)==U_formula(g,k),(g,k)
    mx={}
    for _ in range(60000):
        g=random.choice((2,3)); k=random.randint(1,7)
        # columns = differences of powers of 3, to favour many hits
        S=set()
        while len(S)<k:
            a=3**random.randrange(1,9)-3**random.randrange(0,4)
            if a>=0: S.add(g*a+random.randrange(g))
        c=varpi_count(g,sorted(S),11); assert c<=U_formula(g,k),(g,S,c)
        mx[g,k]=max(mx.get((g,k),0),c)
    print("varpi_g: best random count / U_g(k):",{a:(mx[a],U_formula(*a)) for a in sorted(mx)})
def threshold(g,top):
    """largest k<=top at which the lower bounds proved here (Props 5,6, Theorem 1) do not reach U_g(k)"""
    last=0
    for k in range(1,top):
        lo=min(max(m for m in range(1,40*g) if W(r,m)<=k) for r in range(2,g+1))
        # r=1, q>g
        E=g*(g+1)//2; m=0
        while (g+1)*comb(m+1,2)<=k-E: m+=1
        lo=min(lo,(g+1)*m if k>=E else 0)
        if lo<U_formula(g,k): last=k
    return last
if __name__=="__main__":
    arithmetic()
    done=0;slack={}
    while done<400:
        l=random.randint(3,8); T=random.randint(2,9); G=random.randint(2,min(l,T))
        gam=[random.randrange(G) for _ in range(T)]
        if any(gam==gam[d:]+gam[:d] for d in range(1,T)): continue
        BL=[]
        need_l=[a for a in range(l) if a not in gam]
        for a in need_l+[random.randrange(l) for _ in range(random.randint(1,2))]:
            b={random.randrange(T):a}
            if random.random()<.4: b[random.randrange(T,3*T)]=random.randrange(l)
            BL.append(b)
        A,src,E,f=structure(gam,BL,l)
        if not E: continue
        w=Word(gam,BL)
        if len({f(x) for x in range(l)})<2: continue
        for n in range(0,l-1):
            s=test_c2(w,l,n); slack[s]=slack.get(s,0)+1
        done+=1
    print("construction ok, words:",done,"surplus histogram:",dict(sorted(slack.items())))
    cnt=0;sl={}
    while cnt<150:
        l=random.randint(3,6); T=random.randint(2,7)
        gam=[random.randrange(l) for _ in range(T)]
        if any(gam==gam[d:]+gam[:d] for d in range(1,T)): continue
        bl=[{random.randrange(T):random.randrange(l)} for _ in range(random.randint(l-1,2*l))]
        for b in bl:
            if random.random()<.3: b[random.randrange(T,3*T)]=random.randrange(l)
        A,src,E,ff=structure(gam,bl,l)
        if len(E)!=l-1: continue
        for n in range(l,4*(l-1)):
            s=test_c1(gam,bl,l,n); sl[s]=sl.get(s,0)+1
        cnt+=1
    print("c=1 construction ok, words:",cnt,"surplus:",dict(sorted(sl.items())))
    test_varpi()
    for g in (2,3): print("g",g,"last k not covered by these bounds:",threshold(g,18*g**3+50),"; 18g^3 =",18*g**3)
    print("ALL OK")
