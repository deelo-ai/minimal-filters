#!/usr/bin/env python3
"""Stress the decoding step of Lemma 3.5 directly: for the max-weight independent set I
(and for random independent sets grown greedily), build f_A as in the proof, compute the
exact expected value of the randomized f_B, and check
  E[value] >= sum_{b: |I_b|>=2} Pr[b] / |S(b)|  and  pi_e(x_a) in S(b) for those blocks,
plus |S(b)| <= log2(1/mu_b).  Also checks val(G) >= w(I)/(2 log2(2/w(I))) whenever 2^m*w>=4."""
import sys, random, math, itertools
from fractions import Fraction as Fr
from r2 import gen, val, verts, bit, N, obs_values, criterion, maxw_indep

def decode_check(G,I):
    nA,nB,M,m,E,acc=G
    prb=[0]*nB
    for (a,b,pi) in E: prb[b]+=1
    Ib={b:[z for (bb,z) in I if bb==b] for b in range(nB)}
    fA={}
    for a in range(nA):
        Bs=N(G,a)
        if sum(1 for (b,z) in I if b in Bs)>=2:
            xs=[x for x in acc[a] if len(obs_values(G,a,I,x))<=1]
            assert xs, "criterion broken"
            fA[a]=xs[0]
    tot=Fr(0); lower=Fr(0)
    for b in range(nB):
        if prb[b]==0: continue
        Eb=[(a,pi) for (a,bb,pi) in E if bb==b]
        if len(Ib[b])>=2:
            S={y for y in range(m) if len({bit(z,y) for z in Ib[b]})==1}
            mu=Fr(len(Ib[b]),2**m)
            assert len(S)<=math.log2(1/mu)+1e-9, "subcube"
            for (a,pi) in Eb: assert pi[fA[a]] in S, "proj in S"
            lower+=Fr(prb[b],len(E))/len(S)
        # exact expected wins on block b of random f_B
        labs=[(pi[fA[a]] if a in fA else None, fA.get(a)) for (a,pi) in Eb]
        # f_B(b)=pi_e0(fA(a(e0))) for uniform e0; if fA undefined take label 0 for A
        def lab(a,pi):
            x=fA.get(a,0); return pi[x], (x in acc[a])
        L=[lab(a,pi) for (a,pi) in Eb]
        for (y0,_) in L:
            tot+=Fr(sum(1 for (y,ok) in L if ok and y==y0),len(L))*Fr(1,len(E))
    return tot,lower

def main(seed,T,mb):
    rng=random.Random(seed); n=0; app=0; bad=0; minsl=None
    for t in range(T):
        nA=rng.choice([2,3,4]); nB=rng.choice([1,2,3]); M=rng.choice([2,3])
        G=gen(rng,nA,nB,M,mb,rng.randint(3,8),rng.choice(['free','adv','plant']))
        w,I=maxw_indep(G)
        v=val(G)
        sets=[I]
        # also random maximal independent sets
        V=verts(G)
        for _ in range(3):
            J=[]; order=V[:]; rng.shuffle(order)
            for u in order:
                if criterion(G,J+[u]): J.append(u)
            sets.append(J)
        for J in sets:
            tot,low=decode_check(G,J); n+=1
            if tot<low: bad+=1; print("DECODE FAIL",G,J,tot,low)
            if v<tot: bad+=1; print("VAL<decoded??",G)
        if w>0 and 2**mb*w>=4:
            app+=1; bd=float(w)/(2*math.log2(2/float(w)))
            sl=float(v)-bd; minsl=sl if minsl is None else min(minsl,sl)
            if sl<-1e-12: bad+=1; print("L3.5 FAIL",G,v,w)
    print(dict(sets=n,applicable=app,minslack=minsl,bad=bad))
if __name__=='__main__': main(int(sys.argv[1]),int(sys.argv[2]),int(sys.argv[3]))
