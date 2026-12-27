# Independent from-scratch check of W1 (h = 2A + min_sigma tau_A(Viol)) and W2 (tau* = 2A when every
# nontrivial clause has >=2 literal entries). Points restricted to those lying in some pattern (exact).
# Usage: python3 w1_check.py seed ninst N B
import sys, random, itertools
from pysat.examples.rc2 import RC2
from pysat.formula import WCNF
from scipy.optimize import linprog
import numpy as np
seed,ninst,N,B=map(int,sys.argv[1:5]); random.seed(seed)
A=2**N; addrs=list(itertools.product([0,1],repeat=N))
LET={'T0':'11*','T1':'1*1','BOT':'111','TOP':'***'}
GAM=['0**','1**','*0*','*1*','**0','**1','*01']
def pts(pattern):
    choices=[[c] if c!='*' else ['0','1'] for c in pattern]
    return [''.join(x) for x in itertools.product(*choices)]
bad=0
for inst in range(ninst):
    act={a:random.randrange(B) for a in addrs}
    pats=[]
    for a in addrs:
        for g in GAM:
            blocks=['111']*B; blocks[act[a]]=g
            pats.append(''.join(map(str,a))+''.join(blocks))
    clauses=[]  # (alpha, letters)
    nc=random.randint(1,6)
    for _ in range(nc):
        alpha=''.join(random.choice('01**') for _ in range(N))
        lets=[random.choice(['T0','T1','T0','T1','BOT','BOT','TOP'] if random.random()<0.2 else ['T0','T1','BOT']) for _ in range(B)]
        clauses.append((alpha,lets))
        pats.append(alpha+''.join(LET[l] for l in lets))
    # exact h by MaxSAT over points in some pattern
    P=sorted({p for pat in pats for p in pts(pat)}); vid={p:i+1 for i,p in enumerate(P)}
    w=WCNF()
    for pat in pats: w.append([vid[p] for p in pts(pat)])
    for p in P: w.append([-vid[p]],weight=1)
    r=RC2(w); m=r.compute(); h=sum(1 for x in m if x>0); r.delete()
    # RHS: CSP semantics
    def inspan(alpha,a): return all(c=='*' or c==str(b) for c,b in zip(alpha,a))
    cl=[]
    for alpha,lets in clauses:
        span=[a for a in addrs if inspan(alpha,a)]
        ent={a:lets[act[a]] for a in span}
        if any(v=='TOP' for v in ent.values()): continue
        cl.append((span,ent))
    best=None
    for sig in itertools.product([0,1],repeat=A):
        s=dict(zip(addrs,sig))
        viol=[span for span,ent in cl if not any(v==('T%d'%s[a]) for a,v in ent.items())]
        # min transversal
        for k in range(A+1):
            if any(all(any(a in W for a in sp) for sp in viol) for W in itertools.combinations(addrs,k)):
                break
        best=k if best is None else min(best,k)
    rhs=2*A+best
    # LP tau* (over the same points; domination not needed since all pattern points included)
    nP=len(P); Amat=np.zeros((len(pats),nP))
    for i,pat in enumerate(pats):
        for p in pts(pat): Amat[i,vid[p]-1]=1
    lp=linprog(np.ones(nP),A_ub=-Amat,b_ub=-np.ones(len(pats)),bounds=(0,None),method='highs')
    tau=lp.fun
    hyp=all(sum(1 for v in ent.values() if v in('T0','T1'))>=2 for span,ent in cl)
    flag=''
    if h!=rhs: flag+=' W1FAIL'; bad+=1
    if hyp and abs(tau-2*A)>1e-6: flag+=' W2FAIL'; bad+=1
    print(f"inst {inst} A={A} B={B} m={N+3*B} |P|={nP} h={h} rhs={rhs} tau*={tau:.4f} hyp={hyp}{flag}",flush=True)
print("failures",bad)
