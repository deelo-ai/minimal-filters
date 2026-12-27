#!/usr/bin/env python3
"""Independent refutation checker (refuter #2) for Construction 3.1 / Lemmas 3.3-3.5.
Written from scratch from the statements in approx_2exp.md.
Modes:
  exh SEED N : exhaustive Lemma 3.3 check (every vertex subset) vs explicit edge list (m=2)
  snd SEED N MBIT : Lemma 3.4 completeness + Lemma 3.5 soundness with max-weight independent set
                    (RC2 MaxSAT), Sigma_B size = MBIT (vertex blocks of size 2^MBIT)
"""
import itertools, random, math, sys
from fractions import Fraction as Fr
from pysat.formula import WCNF
from pysat.examples.rc2 import RC2
from pysat.solvers import Minisat22

def gen(rng, nA, nB, M, m, nE, mode):
    # mode: 'plant', 'free', 'adv' (adv: many multi-edges, projections nearly-consistent)
    fA=[rng.randrange(M) for _ in range(nA)]; fB=[rng.randrange(m) for _ in range(nB)]
    E=[]
    for _ in range(nE):
        a=rng.randrange(nA); b=rng.randrange(nB)
        pi=[rng.randrange(m) for _ in range(M)]
        if mode=='plant': pi[fA[a]]=fB[b]
        E.append((a,b,tuple(pi)))
    if mode=='adv':
        # duplicate some (a,b) pairs with different projections
        for _ in range(nE//2):
            a,b,pi=rng.choice(E); pi=list(pi); pi[rng.randrange(M)]=rng.randrange(m); E.append((a,b,tuple(pi)))
    acc=[]
    for a in range(nA):
        S={x for x in range(M) if rng.random()<0.6}
        if mode=='plant': S.add(fA[a])
        acc.append(frozenset(S))
    return nA,nB,M,m,E,acc

def val(G):
    nA,nB,M,m,E,acc=G
    best=Fr(0)
    for fA in itertools.product(range(M),repeat=nA):
        cnt=[[0]*m for _ in range(nB)]
        for (a,b,pi) in E:
            if fA[a] in acc[a]: cnt[b][pi[fA[a]]]+=1
        s=sum(max(c) for c in cnt)
        best=max(best,Fr(s,len(E)))
    return best

def verts(G):
    nA,nB,M,m,E,acc=G
    return [(b,z) for b in range(nB) for z in range(2**m)]

def bit(z,y): return (z>>y)&1

def N(G,a):
    nA,nB,M,m,E,acc=G
    return {b for (aa,b,pi) in E if aa==a}

def obs_values(G,a,X,x):
    """values at label x of observations at a lying in X"""
    nA,nB,M,m,E,acc=G
    return {bit(z,pi[x]) for (aa,b,pi) in E if aa==a for (bb,z) in X if bb==b}

def is_edge(G,Es):
    nA,nB,M,m,E,acc=G
    if not (2<=len(Es)<=2*M): return False
    for a in range(nA):
        Bs=N(G,a)
        if not Bs: continue
        if any(b not in Bs for (b,z) in Es): continue
        if all(len(obs_values(G,a,Es,x))==2 for x in acc[a]): return True
    return False

def criterion(G,I):
    nA,nB,M,m,E,acc=G
    for a in range(nA):
        Bs=N(G,a)
        if sum(1 for (b,z) in I if b in Bs)>=2:
            if not any(len(obs_values(G,a,I,x))<=1 for x in acc[a]): return False
    return True

def exh(seed,T):
    rng=random.Random(seed); bad=0; tested=0
    for t in range(T):
        nA=rng.choice([1,2,3]); nB=rng.choice([1,2,3]); M=2; m=2
        G=gen(rng,nA,nB,M,m,rng.randint(2,6),rng.choice(['plant','free','adv']))
        V=verts(G)
        edges=[frozenset(S) for s in range(2,2*M+1) for S in itertools.combinations(V,s) if is_edge(G,S)]
        for r in range(len(V)+1):
            for I in itertools.combinations(V,r):
                Is=set(I)
                ind=not any(e<=Is for e in edges)
                if ind!=criterion(G,I):
                    bad+=1; print("MISMATCH L3.3",G,I,ind); 
                tested+=1
    print("exh done tested",tested,"bad",bad)

def maxw_indep(G):
    """max weight independent set via MaxSAT using the criterion encoding (criterion validated by exh)."""
    nA,nB,M,m,E,acc=G
    V=verts(G); idx={v:i+1 for i,v in enumerate(V)}; nv=len(V)
    prb=[0]*nB
    for (a,b,pi) in E: prb[b]+=1
    wc=WCNF(); top=nv
    yv={}
    for a in range(nA):
        Bs=N(G,a)
        if not Bs: continue
        Na=[v for v in V if v[0] in Bs]
        ys=[]
        for x in acc[a]:
            for beta in (0,1):
                top+=1; y=top; ys.append(y)
                for (aa,b,pi) in E:
                    if aa!=a: continue
                    for z in range(2**m):
                        if bit(z,pi[x])!=beta: wc.append([-y,-idx[(b,z)]])
        for u,v in itertools.combinations(Na,2):
            wc.append([-idx[u],-idx[v]]+ys)
    D=len(E)*2**m
    for v in V:
        if prb[v[0]]: wc.append([idx[v]],weight=prb[v[0]])
    with RC2(wc) as s:
        mod=s.compute(); 
        I=[v for v in V if mod[idx[v]-1]>0]
    w=Fr(sum(prb[b] for (b,z) in I),D)
    return w,I

def chi_le(G,c):
    nA,nB,M,m,E,acc=G
    V=verts(G)
    # colour classes independent: use criterion with selector vars per class
    idx={}; top=0
    for v in V:
        for k in range(c): top+=1; idx[(v,k)]=top
    cl=[]
    for v in V: cl.append([idx[(v,k)] for k in range(c)])
    for k in range(c):
        for a in range(nA):
            Bs=N(G,a)
            if not Bs: continue
            Na=[v for v in V if v[0] in Bs]; ys=[]
            for x in acc[a]:
                for beta in (0,1):
                    top+=1; y=top; ys.append(y)
                    for (aa,b,pi) in E:
                        if aa!=a: continue
                        for z in range(2**m):
                            if bit(z,pi[x])!=beta: cl.append([-y,-idx[((b,z),k)]])
            for u,v in itertools.combinations(Na,2): cl.append([-idx[(u,k)],-idx[(v,k)]]+ys)
    with Minisat22(bootstrap_with=cl) as s: return s.solve()

def snd(seed,T,mb):
    rng=random.Random(seed); st=dict(trials=0,yes=0,applicable=0,minslack=None,bad=0)
    for t in range(T):
        nA=rng.choice([2,3]); nB=rng.choice([2,3]); M=rng.choice([2,3]); m=mb
        G=gen(rng,nA,nB,M,m,rng.randint(3,7),rng.choice(['plant','free','adv','adv']))
        v=val(G); st['trials']+=1
        if v==1:
            st['yes']+=1
            if not chi_le(G,2): st['bad']+=1; print("COMPLETENESS FAIL",G)
        w,I=maxw_indep(G)
        # verify I independent via explicit criterion
        assert criterion(G,I)
        eps=w
        if eps>0 and 2**m*eps>=4:
            st['applicable']+=1
            bound=float(eps)/(2*math.log2(2/float(eps)))
            slack=float(v)-bound
            if st['minslack'] is None or slack<st['minslack']: st['minslack']=slack
            if slack< -1e-12: st['bad']+=1; print("SOUNDNESS FAIL",G,v,eps,bound)
    print(st)

if __name__=='__main__':
    if sys.argv[1]=='exh': exh(int(sys.argv[2]),int(sys.argv[3]))
    else: snd(int(sys.argv[2]),int(sys.argv[3]),int(sys.argv[4]))
