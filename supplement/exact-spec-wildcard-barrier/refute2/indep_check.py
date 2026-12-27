# Independent from-scratch check of W1 (wildcard identity) and W2 (LP value),
# over ALL 2^m points (no geometric domination assumed), with adversarial act maps.
import sys, itertools, random
import numpy as np
from scipy.optimize import milp, LinearConstraint, Bounds, linprog

LET = {'T0':'11*','T1':'1*1','BOT':'111','STAR':'***'}
GAM = ['0**','1**','*0*','*1*','**0','**1','*01']

def contains(pat, x):  # pat str over 01*, x tuple of bits
    return all(p=='*' or int(p)==b for p,b in zip(pat,x))

def build(N,B,act,clauses):
    A=2**N; pats=[]
    addrs=list(itertools.product([0,1],repeat=N))
    for a in addrs:
        for g in GAM:
            blocks=['111']*B; blocks[act[a]]=g
            pats.append(''.join(map(str,a))+''.join(blocks))
    for (alpha,lam) in clauses:
        pats.append(alpha+''.join(LET[l] for l in lam))
    return pats

def hit_number(pats,m,lp=False):
    pts=list(itertools.product([0,1],repeat=m))
    # incidence as frozensets; remove dominated points
    inc={}
    for x in pts:
        s=frozenset(i for i,p in enumerate(pats) if contains(p,x))
        if s: inc[s]=1
    sets=list(inc)
    sets.sort(key=len,reverse=True)
    keep=[]
    for s in sets:
        if not any(s<=t for t in keep): keep.append(s)
    P=len(pats); n=len(keep)
    M=np.zeros((P,n))
    for j,s in enumerate(keep):
        for i in s: M[i,j]=1
    assert (M.sum(1)>0).all()
    c=np.ones(n)
    if lp:
        r=linprog(c,A_ub=-M,b_ub=-np.ones(P),bounds=(0,1),method='highs')
        return r.fun
    r=milp(c,constraints=LinearConstraint(M,lb=np.ones(P)),integrality=np.ones(n),bounds=Bounds(0,1))
    return round(r.fun)

def csp_side(N,B,act,clauses):
    addrs=list(itertools.product([0,1],repeat=N)); A=len(addrs); idx={a:i for i,a in enumerate(addrs)}
    cl=[]  # (span set, lits set of (addr,l), trivial)
    for alpha,lam in clauses:
        span=[a for a in addrs if all(p=='*' or int(p)==b for p,b in zip(alpha,a))]
        letters=[lam[act[a]] for a in span]
        if 'STAR' in letters: continue
        lits={(idx[a],0 if l=='T0' else 1) for a,l in zip(span,letters) if l!='BOT'}
        cl.append((frozenset(idx[a] for a in span),lits))
    best=None
    for sig in itertools.product([0,1],repeat=A):
        viol=[sp for sp,lits in cl if not any(sig[i]==l for i,l in lits)]
        # min transversal
        for k in range(A+1):
            if best is not None and k>=best: break
            if any(all(set(W)&sp for sp in viol) for W in itertools.combinations(range(A),k)):
                best=k if best is None else min(best,k); break
    return 2*A+best, best, cl

def rand_inst(N,B,rng,mode):
    addrs=list(itertools.product([0,1],repeat=N))
    if mode=='weight': act={a:sum(a)%B for a in addrs}
    elif mode=='const': act={a:0 for a in addrs}
    else: act={a:rng.randrange(B) for a in addrs}
    k=rng.randint(1,6); clauses=[]
    for _ in range(k):
        alpha=''.join(rng.choice('01**') for _ in range(N))
        lam=[rng.choice(['T0','T1','T0','T1','BOT','BOT','STAR'][:7 if rng.random()<0.2 else 6]) for _ in range(B)]
        clauses.append((alpha,lam))
    return act,clauses

if __name__=='__main__':
    seed=int(sys.argv[1]); cnt=int(sys.argv[2]); N=int(sys.argv[3]); B=int(sys.argv[4]); mode=sys.argv[5]
    rng=random.Random(seed); bad=0; above=0
    for t in range(cnt):
        act,clauses=rand_inst(N,B,rng,mode)
        pats=build(N,B,act,clauses); m=N+3*B
        h=hit_number(pats,m); rhs,tau,cl=csp_side(N,B,act,clauses)
        A=2**N; lp=hit_number(pats,m,lp=True)
        w2=all(len(l)>=2 for _,l in cl)
        flag='' if h==rhs else ' MISMATCH'
        if h!=rhs: bad+=1
        if h>2*A: above+=1
        print(f"t={t} m={m} A={A} h={h} 2A+tau={rhs} tau*={lp:.4f} W2hyp={w2} mu={tau/A:.3f}{flag}",flush=True)
        if w2 and abs(lp-2*A)>1e-6: print("  W2 VIOLATION",clauses)
    print("mismatches",bad,"h>2A",above)
