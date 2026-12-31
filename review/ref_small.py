"""Referee: brute-force lower bounds of p(k), k<=6, on explicit long prefixes (cases N,H,U), hill-climbing over S.
Compare with Lemma 1, Theorem 1 and (informatively) U_g(k)."""
import numpy as np, random, sys
from math import comb
from ref_ineq import Uexp
rng=random.Random(int(sys.argv[1]) if len(sys.argv)>1 else 5)
N=60000
def base(kind):
    n=np.arange(N)
    if kind=="sturm": return ((n+1)*0.6180339887498949+0.1234)//1-(n*0.6180339887498949+0.1234)//1
    if kind=="toep":  # period doubling
        v=np.zeros(N,int); m=n+1
        while True:
            e=m%2==0
            if not e.any(): break
            m=np.where(e,m//2,m); v=v+e
            if (m%2==1).all(): break
        return v%2
    if kind=="tm": return np.array([bin(i).count("1")%2 for i in range(N)])
    if kind=="runs": # 0^j 1^j growing
        out=[];j=1
        while len(out)<N: out+= [0]*j+[1]*j; j=int(j*1.3)+1
        return np.array(out[:N])
    if kind=="slip": # period (0,1,1) with phase slips -> case H mod 3
        out=[];j=2
        while len(out)<N: out+=[0,1,1]*j+[1]; j=int(j*1.3)+1
        return np.array(out[:N])
    if kind=="runsmix": # runs of 0 and runs of Sturmian
        a=base("sturm"); b=base("runs"); return a*b
    if kind=="per": return np.array([0,1,1,0,1])[n%5]
    if kind=="const": return n*0
def extra(w,ell,mode):
    w=w.astype(int).copy(); have=set(w.tolist()); new=[x for x in range(ell) if x not in have]
    pos=[int(20*1.35**i) for i in range(200)]; pos=[p for p in pos if p<N]
    if mode=="sparse":
        for i,p in enumerate(pos): 
            if new: w[p]=new[i%len(new)]
    if mode=="pairs":
        for i,p in enumerate(pos):
            if new:
                w[p]=new[i%len(new)]
                if p+1<N: w[p+1]=new[(i+1)%len(new)]
    if mode=="attached": # new letter always just before a long clean stretch, clusters 3 long
        for i,p in enumerate(pos):
            if new and p+2<N: w[p:p+3]=new[i%len(new)]
    if mode=="fs":
        T=[7*5**i for i in range(1,8)]; import itertools
        for r in range(1,8):
            for J in itertools.combinations(range(7),r):
                p=sum(T[j] for j in J)
                if p<N and new: w[p]=new[(r+J[0])%len(new)]
    return w
def count(w,S,ell):
    M=N-max(S); pw=np.zeros(M,np.int64)
    c=(8**w).astype(np.int64)
    for q in S: pw+=c[q:q+M]
    return len(np.unique(pw))
def climb(w,k,ell,target,D=3000,tries=6,steps=250):
    best=0
    for _ in range(tries):
        S=rng.sample(range(D),k); v=count(w,S,ell)
        for _ in range(steps):
            S2=list(S); i=rng.randrange(k); S2[i]=rng.choice([rng.randrange(D),max(0,S2[i]+rng.choice([-5,-1,1,5]))])
            if len(set(S2))<k: continue
            v2=count(w,S2,ell)
            if v2>=v: S,v=S2,v2
            if v>=target: return v
        best=max(best,v)
    return best
low={}
for kind in ("sturm","toep","tm","runs","slip","runsmix","per","const"):
    for mode in ("sparse","pairs","attached","fs"):
        for ell in (3,4,5):
            w=extra(base(kind),ell,mode); g=ell-1
            if len(set(w.tolist()))<ell: continue
            for k in (1,2,3,4):
                m=1
                while comb(m+1,2)<=g*k: m+=1
                NH=kind not in("per","const")
                tgt=max(m,(ell if k==1 else -(-(g+5)//2) if k==2 else k+g) if NH else m); tgt=max(tgt,Uexp(g,k) if k!=2 else tgt)
                v=climb(w,k,ell,tgt)
                if v<tgt: low[(kind,mode,ell,k)]=(v,tgt,"m",m)
print("instances where search stayed below target:",low)
