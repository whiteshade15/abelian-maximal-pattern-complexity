"""Runs ref_words.section34 with larger k and tallies which branch of the proof was exercised."""
import random
from math import comb
from collections import Counter
from ref_words import *
rng=random.Random(99); C=Counter(); eq=Counter()
for it in range(1500):
    ell=rng.randint(3,6); W=make_word(rng,ell,rng.choice(["sparse","tail","fs","both"]))
    F,comp=forest(ell,W[0],W[1],W[3],rng); r=len(F); c=ell-r; g=ell-1
    k=rng.randint(2,40); m=1
    while comb(m+1,2)<=g*k: m+=1
    n=m-1
    if m<=ell: br="m<=l"
    elif c>=2: br="Prop5" if m<=2*g else "Prop6"
    elif n>=4*r: br="4a" 
    elif W[0]==1: br="4b"
    elif n<=2*r: br="4c"
    else: br="4d i>r" if n-2*r>r else "4d i<=r"
    try: m,cnt=section34(W,ell,F,comp,k,rng)
    except RuntimeError as e: C[br,str(e)]+=1; continue
    assert cnt>=m; C[br]+=1; eq[br]+=cnt==m
print(dict(C)); print("count equals m:",dict(eq))
