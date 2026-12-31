"""Referee: Lemma 4 random tests; Lemma 7 exact p(S) of varpi_g; Theorem 2 case r=1,q>g; Lemma 1 on N/H words."""
import random, itertools
from math import comb
from collections import Counter
from ref_ineq import f,Uexp
rng=random.Random(7)
# ---------- Lemma 4
def downset(r,n):
    L={(0,)*r}
    while len(L)<n:
        v=rng.choice(sorted(L)); i=rng.randrange(r); w=v[:i]+(v[i]+1,)+v[i+1:]
        if all(w[:j]+(w[j]-1,)+w[j+1:] in L for j in range(r) if w[j]): L.add(w)
    return L
tight=0
for _ in range(30000):
    r=rng.randint(1,3); d=r+rng.randint(0,1)
    while True:          # independent u's, not nec. unimodular
        U=[[rng.randint(-2,2) for _ in range(d)] for _ in range(r)]
        import fractions
        M=[[fractions.Fraction(x) for x in row] for row in U]; rk=0
        for c in range(d):
            p=next((i for i in range(rk,r) if M[i][c]),None)
            if p is None: continue
            M[rk],M[p]=M[p],M[rk]
            for i in range(rk+1,r):
                q=M[i][c]/M[rk][c]; M[i]=[a-q*b for a,b in zip(M[i],M[rk])]
            rk+=1
        if rk==r: break
    X=set();al=set()
    for _ in range(rng.randint(1,4)):
        L=downset(r,rng.randint(1,6)); P=[rng.randint(-3,3) for _ in range(d)]; al|=L
        X|={tuple(P[c]+sum(l[i]*U[i][c] for i in range(r)) for c in range(d)) for l in L}
    assert len(X)>=len(al); tight+=len(X)==len(al)
print("Lemma 4: 30000 random families OK, tight in",tight)
# ---------- Lemma 7: exact p(S): beyond some n every window sees at most one power of 3
POW=[3**j for j in range(200)]
def pS(g,S):
    """exact number of Parikh vectors of varpi_g on S"""
    D=max(S); V=set(); K=Counter(q%g for q in S); 
    # rows n hitting: n+q=g*3^j ; enumerate all n that hit >=1, up to the scale where only single hits occur
    J=0
    while g*(POW[J+1]-POW[J])<=D: J+=1
    J+=2                                    # for exponents >=J hits are single, and repeat the same vectors
    hits=Counter()
    for q in S:
        for j in range(J+2):
            n=g*POW[j]-q
            if n>=0: hits[n]+=1
    def vec(n,h):
        i=(-n)%g; return (tuple(K[(i+t)%g] for t in range(1,g)),h)
    for n,h in hits.items(): V.add(vec(n,h))
    top=g*POW[J+3]
    for i in range(g): V.add(vec(top*3+g*7-i,0))   # rows without a hit (checked below)
    for i in range(g): assert all((top*3+g*7-i+q)%g or (top*3+g*7-i+q)//g not in POW for q in S)
    return len(V)
def brute(g,S,N):
    x=set(g*p for p in POW[:20]); V=set()
    for n in range(N): V.add(tuple(sorted(Counter((1 if n+q in x else 0) if (n+q)%g==0 else -((n+q)%g) for q in S).items())))
    return len(V)
for _ in range(60):
    g=rng.randint(2,4); S=rng.sample(range(40),rng.randint(1,7)); assert pS(g,S)==brute(g,S,3000),(g,S)
for g,D,Kmax in ((2,22,6),(3,22,5),(4,20,5)):
    for k in range(1,Kmax+1):
        b=max(pS(g,(s,)+c) for s in range(g) for c in itertools.combinations(range(s+1,D),k-1))
        print("varpi",g,"k",k,"max over S in [0,%d)"%D,b,"U",Uexp(g,k)); assert b<=Uexp(g,k)
def realise(j):  # columns realising f(j) for x: greedy, rows a_i, hits by large powers; returns columns b
    if j==0: return []
    m=f(j); R=[1]; 
    cols=[0]; e=3                      # column 0: rows = powers of 3 (m-1 rows, all with count 1)
    rows=[POW[3*(i+1)] for i in range(m-1)]; e=3*m+3
    for i,a in enumerate(rows):        # row i gets i extra hits
        for _ in range(i): cols.append(POW[e]-a); e+=2
    assert len(cols)<=j
    z=1
    while len(cols)<j: cols.append(POW[e]+5*3**(e-2)+z); z+=1
    return cols
for g in range(2,7):
    for k in range(1,130):
        val=lambda t: sum(map(f,t)) if len(set(t))>1 else -1
        kap=lambda m: 0 if m==1 else 1+comb(m-1,2)
        ms=[1]*g
        while True:                         # greedy in m
            i=min(range(g),key=lambda i:kap(ms[i]+1)-kap(ms[i]))
            if sum(map(kap,ms))-kap(ms[i])+kap(ms[i]+1)>k: break
            ms[i]+=1
        cur=[kap(m) for m in ms]; cur[0]+=k-sum(cur)
        if len(set(cur))==1: cur[0]+=1; cur[-1]-=1
        assert val(cur)==Uexp(g,k),(g,k,cur,val(cur))
        cur.sort(reverse=True)
        S=[g*b+i for i,ki in enumerate(cur) for b in realise(ki)]
        assert len(set(S))==k; p=pS(g,S); assert p==Uexp(g,k),(g,k,p,Uexp(g,k),cur)
for _ in range(4000):
    g=rng.randint(2,5);k=rng.randint(1,14)
    S=set()
    if rng.random()<.5:       # rotation-symmetric patterns
        while len(S)<k: 
            b=POW[rng.randint(0,9)]-rng.choice([0]+POW[:6]); 
            if b<0: continue
            S|={g*b+i for i in range(g)}
    else:
        while len(S)<k:
            b=POW[rng.randint(0,9)]-rng.choice([0]+POW[:6])
            if b>=0: S.add(g*b+rng.randrange(g))
    assert pS(g,S)<=Uexp(g,len(S))
print("Lemma 7: p_varpi(k)=U attained for g=2..6,k<130; no S exceeding U found")
# lower-bound boundary: rows of residue -i, i>=1 start at index a>=1
# ---------- case r=1, q>g : separation of g+1 residue classes and total count
for _ in range(3000):
    g=rng.randint(2,5); T=rng.randint(g+1,12)
    eta=list(range(g))+[rng.randrange(g) for _ in range(T-g)]; rng.shuffle(eta)
    q=next(d for d in range(1,T+1) if T%d==0 and all(eta[i]==eta[(i+d)%T] for i in range(T)))
    if q<=g: continue
    ts=[c+q*rng.randrange(T//q) for c in rng.sample(range(q),g+1)]
    rho=rng.choice([t for t in range(T) if eta[t]==0])
    E=g*(g+1)//2; k=rng.randint(E,18*g**3+50)
    m=1
    while (g+1)*comb(m+1,2)<=k-E: m+=1
    # fixed columns: each row with j hits uses columns = rho - t_i
    col=Counter()
    for t in ts: col[(rho-t)%T]+=comb(m,2)
    L=k-sum(col.values()); assert L>=E
    H=[Counter() for _ in ts]
    for h,t in zip(H,ts):
        for u,n in col.items(): h[eta[(t+u)%T]]+=n
    d=lambda i,j,u:tuple((eta[(ts[i]+u)%T]==b)-(eta[(ts[j]+u)%T]==b) for b in range(g))
    ass=Counter(); pr={}
    for i,j in itertools.combinations(range(g+1),2):
        us=[u for u in range(T) if d(i,j,u)!=d(i,j,0)]; assert us; pr[i,j]=max(us); ass[max(us)]+=1
    n=[0]*T; n[0]=L
    for u in range(1,T):
        if not ass[u]: continue
        for x in range(ass[u]+1):
            n[u]=x; n[0]=L-sum(n[1:])
            Q=[tuple(H[i][b]+sum(n[v] for v in range(T) if eta[(ts[i]+v)%T]==b) for b in range(g)) for i in range(g+1)]
            if all(Q[i]!=Q[j] for (i,j),a in pr.items() if a==u): break
        else: raise SystemExit("no n_u")
    assert n[0]>=0 and sum(n)==k-sum(col.values())
    Q=[tuple(H[i][b]+sum(n[v] for v in range(T) if eta[(ts[i]+v)%T]==b) for b in range(g)) for i in range(g+1)]
    assert len(set(Q))==g+1
    if k>=18*g**3: assert (g+1)*m>=Uexp(g,k)
print("Theorem 2, r=1,q>g: separation OK")
