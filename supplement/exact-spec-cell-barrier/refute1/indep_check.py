"""Refuter-1 independent check of Theorem Q (index family) and kappa<=min_sep.
Own NFA construction (not layered by guessed k: states (p,k,b) built differently),
kappa by SAT colouring of cell-conflict graph, min_sep by SAT on the *closed-cover*
characterisation (Lemma 2.1) -- a different encoding from the author's DFA/reachable-pairs one.
usage: python3 indep_check.py NMAX"""
import sys, itertools
from pysat.solvers import Glucose4
from pysat.formula import IDPool

def index_nfa(n):
    # states: 'S' start; ('a',p,k) before position k (p bits read, p<=k); ('b',p,k,bit) after recording
    # ('d',k,b) depth-2 ; 'A','R'
    T = {}
    def add(u,a,v): T.setdefault((u,a),set()).add(v)
    def node(p,k,bit):
        return ('S',) if p==0 else (('a',p,k) if bit is None else ('b',p,k,bit))
    for k in range(n):
        for p in range(n):
            for bit in ([None] if p<=k else [0,1]):
                for x in (0,1):
                    nb = x if p==k else bit
                    add(node(p,k,bit), x, node(p+1,k,nb))
    for k in range(n):
        for b in (0,1):
            add(('b',n,k,b),'#','A'); add(('b',n,k,b),('y',k),('d',k,b)); add(('d',k,b),'#','R')
    for k1 in range(n):
        for k2 in range(n):
            if k1!=k2:
                for b1 in (0,1):
                    s=('s',k1,b1,k2,1-b1); add(('d',k1,b1),s,'A'); add(('d',k2,1-b1),s,'R')
    alph = sorted({a for (_,a) in T}, key=str)
    return T, alph, frozenset([('S',)]), {'A'}, {'R'}

def cells(T, alph, I):
    seen={I}; st=[I]
    while st:
        S=st.pop()
        for a in alph:
            U=frozenset(v for u in S for v in T.get((u,a),()))
            if U and U not in seen: seen.add(U); st.append(U)
    return seen

def bad(T, alph, states, F1, F0):
    B=set((p,q) for p in F1 for q in F0)|set((q,p) for p in F1 for q in F0)
    changed=True
    while changed:
        changed=False
        for u in states:
            for v in states:
                if (u,v) in B: continue
                for a in alph:
                    if any((x,y) in B for x in T.get((u,a),()) for y in T.get((v,a),())):
                        B.add((u,v)); changed=True; break
    return B

def kappa(C, B):
    C=list(C); m=len(C)
    E=[(i,j) for i in range(m) for j in range(i+1,m) if any((p,q) in B for p in C[i] for q in C[j])]
    for k in range(1,m+1):
        pool=IDPool(); s=Glucose4()
        for i in range(m): s.add_clause([pool.id((i,c)) for c in range(k)])
        for i,j in E:
            for c in range(k): s.add_clause([-pool.id((i,c)),-pool.id((j,c))])
        if s.solve(): return k

def minsep_closed_cover(T, alph, I, R, B, lo):
    R=sorted(R, key=str)
    for k in range(lo, 4*len(R)):
        pool=IDPool(); s=Glucose4()
        x=lambda v,i: pool.id(('x',v,i)); t=lambda i,a,j: pool.id(('t',i,a,j))
        for v in I: s.add_clause([x(v,0)])
        for i in range(k):
            for u in R:
                for v in R:
                    if (u,v) in B and str(u)<=str(v): s.add_clause([-x(u,i),-x(v,i)])
            for a in alph:
                s.add_clause([t(i,a,j) for j in range(k)])
                for j in range(k):
                    for u in R:
                        for v in T.get((u,a),()):
                            s.add_clause([-t(i,a,j),-x(u,i),x(v,j)])
        if s.solve(): return k

if __name__=='__main__':
    for n in range(2,int(sys.argv[1])+1):
        T,alph,I,F1,F0=index_nfa(n)
        C=cells(T,alph,I)
        assert all(not(S&F1 and S&F0) for S in C)
        R=set().union(*C); states=set(R)
        B=bad(T,alph,states,F1,F0)
        kap=kappa(C,B)
        ms=minsep_closed_cover(T,alph,I,R,B,kap)
        print(f"n={n} |R|={len(R)} cells={len(C)} kappa={kap} minsep(closed-cover SAT)={ms}",flush=True)
