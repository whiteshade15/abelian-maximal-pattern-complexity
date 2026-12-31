"""Referee: explicit words in case U, moves M0-M3 executed on the word itself, true Parikh vectors counted.
Words are functions on N0 (big integers).  Written from PROOF.md text only."""
import random, itertools, sys
from math import comb
from collections import defaultdict
B=10**6                       # scales
def make_word(rng,ell,style):
    """gamma of period T, residues' alphabets A_t with gamma_t in A_t; perturbation set D given by `style`."""
    while True:
        T=rng.randint(1,6); let=list(range(ell))
        ng=rng.randint(1,min(T,ell)); base=rng.sample(let,ng)
        gam=[rng.choice(base) for _ in range(T)]
        if any(T%d==0 and all(gam[i]==gam[(i+d)%T] for i in range(T)) for d in range(1,T)): continue
        A=[{x} for x in gam]
        for x in let:
            if x not in gam or rng.random()<.3: A[rng.randrange(T)].add(x)
        if all(len(a)==1 for a in A): continue
        break
    pert=[(t,a) for t in range(T) for a in sorted(A[t]-{gam[t]})]; rng.shuffle(pert)
    alt=[sorted(a) for a in A]; salt=rng.randrange(10**9)
    P=len(pert)
    # scale j main event at position B**j + off(j), residue/letter pert[j%P]
    def cen(j):
        t,_=pert[j%P]; z=B**j; return z+(t-z)%T
    import functools
    clusters=sorted({0,1,2,3,5,T,2*T,7*T}|{T*4**i for i in range(60)}|{1+3**i for i in range(80)}) if style in("tail","both") else []
    cl=set(clusters)
    def h(*a): return hash((salt,)+a)
    def letter(n):
        t=n%T
        if n<B: return gam[t]
        j=0; 
        while B**(j+1)<=n: j+=1
        if n==cen(j): return pert[j%P][1]
        if style in("tail","both"):       # structured left tail v_e (infinitely many perturbations) and right tail
            d=cen(j)-n
            if d>0 and d in cl and len(alt[t])>1: return alt[t][h(d,j%P)%len(alt[t])]
            if d<0 and -d in cl and -d<B**j//10 and len(alt[t])>1: return alt[t][h(-d,j%P,1)%len(alt[t])]
            # left tail may cross below B**j:
        if style in("tail","both") :
            pass
        if style in("fs","both"):         # finite sums set (recurrent, "non sparse")
            J=[];x=n;i=j;ok=True
            while x>0 and i>=1:
                c=T*B**i
                if x>=c and x<2*c: x-=c; J.append(i)
                elif x>=2*c: ok=False;break
                i-=1
            if ok and J and x<T:
                a=alt[x%T]; 
                if len(a)>1: return a[h(len(J)%3,J[-1]%2,x)%len(a)]
        return gam[t]
    return T,gam,A,pert,cen,letter
def forest(ell,T,gam,pert,rng):
    par=list(range(ell))
    def fd(x):
        while par[x]!=x:x=par[x]
        return x
    F=[]
    for (t,a) in rng.sample(pert,len(pert)):
        x=gam[t]
        if fd(x)!=fd(a): par[fd(x)]=fd(a); F.append((t,x,a))
    comp={v:fd(v) for v in range(ell)}
    return F,comp
class Build:
    def __init__(s,W,rng):
        s.T,s.gam,s.A,s.pert,s.cen,s.al=W; s.rng=rng; s.rows=[];s.cols=[];s.scale=2
        s.info=[]
    def ev(s,e,scale):              # event of N_e at scale >= scale
        t,x,a=e; j=scale
        while s.pert[j%len(s.pert)]!=(t,a): j+=1
        return j,s.cen(j)
    def blank(s,z,q): return s.al(z+q)==s.gam[(z+q)%s.T]
    def m0(s,F):
        s.cols.append(0)
        for e in F:
            j,Z=s.ev(e,s.scale); assert s.al(Z)==e[2]; s.rows.append(Z); s.info.append((e[0],{e:1})); s.scale=j+1
    def m1(s,t):
        """z of order B^scale, generic, congruent t; blank at all columns; also usable for hits (checked in m2)"""
        for _ in range(3000):
            z=s.rng.randrange(B**s.scale,B**s.scale*50); z+=(t-z)%s.T
            if all(s.blank(z,q) for q in s.cols): s.rows.append(z); s.info.append((t%s.T,{})); s.scale+=1; return
        raise RuntimeError("M1 failed")
    def m2(s,e):
        z=s.rows[-1]; j=s.scale
        for _ in range(40):
            j,Z=s.ev(e,j); q=Z-z
            if q>0 and q not in s.cols and s.al(z+q)==e[2] and all(s.blank(zz,q) for zz in s.rows[:-1]):
                s.cols.append(q); s.info[-1][1][e]=s.info[-1][1].get(e,0)+1
                assert (q-(e[0]-z))%s.T==0; s.scale=j+1; return
            j+=1
        raise RuntimeError("M2 failed")
    def m3(s,u):
        for _ in range(3000):
            q=s.rng.randrange(B**s.scale,B**s.scale*50); q+=(u-q)%s.T
            if q not in s.cols and all(s.blank(z,q) for z in s.rows): s.cols.append(q); return
        raise RuntimeError("M3 failed")
    def finish(s,k,u=0):
        assert len(s.cols)<=k,("cost",len(s.cols),k)
        while len(s.cols)<k: s.m3(u)
        for t in range(s.T): s.m1(t)
    def count(s):
        V=set(); assert len(set(s.cols))==len(s.cols)
        for z,(t,lam) in zip(s.rows,s.info):
            d=defaultdict(int)
            for q in s.cols: d[s.al(z+q)]+=1
            p=defaultdict(int)
            for q in s.cols: p[s.gam[(t+q)%s.T]]+=1
            for (r,x,a),n in lam.items(): p[a]+=n; p[x]-=n
            assert {x:v for x,v in d.items() if v}=={x:v for x,v in p.items() if v},"vector formula fails"
            V.add(tuple(sorted((x,v) for x,v in d.items() if v)))
        return len(V)
def lightest(r,m):
    out=[];w=0
    while len(out)<m:
        for c in itertools.combinations_with_replacement(range(r),w):
            v=[0]*r
            for i in c: v[i]+=1
            out.append(v)
        w+=1
    return out[:m]
def section34(W,ell,F,comp,k,rng):
    """best m with C(m,2)<=gk by the proof's recipe; returns (m,count)"""
    g=ell-1;r=len(F);T,gam=W[0],W[1]; m=1
    while comb(m+1,2)<=g*k: m+=1
    b=Build(W,rng); c=ell-r
    if k==1: return m,ell
    if c>=2:
        blocks=sorted(set(comp.values())); s_h={h:[t for t in range(T) if comp[gam[t]]==h] for h in blocks}
        assert all(s_h.values())
        if m<=2*g:
            n=max(0,m-ell); assert k>=2*n+1
            pairs=[(h,e) for h in blocks for e in F if comp[e[1]]!=h]; assert len(pairs)>=n
            b.m0(F)
            for h,e in rng.sample(pairs,n): b.m1(rng.choice(s_h[h])); b.m2(e)
            b.finish(k); return m,b.count()
        # Prop 6
        q,rest=divmod(m,c); sizes=[q+1]*rest+[q]*(c-rest)
        # choose s_h with sigma as in Lemma 7.7
        edges=defaultdict(list)
        for t in range(T): edges[comp[gam[t]]].append((comp[gam[(t+1)%T]],t))
        best=None
        for ch in itertools.product(*[edges[h] for h in blocks]):
            # affine independence: functional graph has exactly one cycle
            sg={h:x[0] for h,x in zip(blocks,ch)}; cyc=set()
            for h in blocks:
                y=h
                for _ in range(c): y=sg[y]
                C=set()
                while y not in C: C.add(y); y=sg[y]
                cyc.add(frozenset(C))
            if len(cyc)==1: best={h:x[1] for h,x in zip(blocks,ch)};break
        assert best
        b.cols=[]
        for h,mh in zip(blocks,sizes):
            for lam in lightest(r,mh):
                b.m1(best[h])
                for e,x in zip(F,lam):
                    for _ in range(x): b.m2(e)
        L=k-len(b.cols); assert L>=c-1
        base=list(b.cols); top=0
        for i in range(c):
            b.cols=list(base)
            for _ in range(i): b.m3(0)
            for _ in range(L-i): b.m3(1)
            top=max(top,b.count())
        return m,top
    n=m-1
    if m<=ell: b.m0(F); b.finish(k); return m,b.count()
    if n>=4*r or T==1:
        ls=lightest(r,m)
        t=rng.randrange(T)
        if n<4*r: b.m0(F); ls=[v for v in ls if sum(v)>=2]; t=0
        for lam in ls:
            b.m1(t)
            for e,x in zip(F,lam):
                for _ in range(x): b.m2(e)
        b.finish(k); return m,b.count()
    b.m0(F)
    if n<=2*r:
        for e in rng.sample(F,n-r): b.m1(e[0]); b.m2(e); b.m2(e)
        b.finish(k); return m,b.count()
    i=n-2*r;w=min(i,r);i2=i-w
    jobs=[(e[0],e,2) for e in F]+[(e[0],e,3) for e in rng.sample(F,i2)]+\
         [(rng.choice([t for t in range(T) if gam[t]!=e[1]]),e,1) for e in rng.sample(F,w)]
    rng.shuffle(jobs)
    for t,e,h in jobs:
        b.m1(t)
        for _ in range(h): b.m2(e)
    b.finish(k); return m,b.count()
if __name__=="__main__":
    rng=random.Random(int(sys.argv[1]) if len(sys.argv)>1 else 1); N=int(sys.argv[2]) if len(sys.argv)>2 else 600
    st=defaultdict(int); fails=[]
    for it in range(N):
        ell=rng.randint(3,6); style=rng.choice(["sparse","tail","fs","both"])
        W=make_word(rng,ell,style); F,comp=forest(ell,W[0],W[1],W[3],rng); r=len(F); c=ell-r
        if len(set(comp.values()))!=c: raise SystemExit("comp")
        for k in sorted(rng.sample(range(1,26),4)):
            try: m,cnt=section34(W,ell,F,comp,k,rng)
            except RuntimeError as ex: st[(style,str(ex))]+=1; continue
            st[(style,"ok" if cnt>=m else "FAIL")]+=1
            if cnt<m: fails.append((it,ell,style,W[0],W[1],W[3],F,k,m,cnt))
            st["case c>=2" if c>1 else "case c=1,T=1" if W[0]==1 else "case c=1,T>=2"]+=1
    for x in sorted(st.items(),key=str): print(*x)
    print("fails",len(fails),fails[:3])
