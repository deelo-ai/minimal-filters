# Independent refuter-3 check of W1 (all points, SAT) and of the bound mu <= 1/(d+1)
import itertools, random, sys
from pysat.formula import CNF
from pysat.card import CardEnc, EncType
from pysat.solvers import Solver
T={'T0':'11*','T1':'1*1','B':'111','S':'***'}
GAM=['0**','1**','*0*','*1*','**0','**1','*01']
def instance(N,B,nc,rng,minlit2=False,hash_=False):
    A=list(itertools.product('01',repeat=N))
    act={a:(rng.randrange(B) if hash_ else (int(''.join(a),2)%B)) for a in A}
    cls=[]
    while len(cls)<nc:
        d=rng.randrange(0,N+1) if not minlit2 else rng.randrange(1,N+1)
        free=set(rng.sample(range(N),d))
        alpha=''.join('*' if i in free else rng.choice('01') for i in range(N))
        lets=[rng.choice(['T0','T1','T0','T1','B','S'] if not minlit2 else ['T0','T1','B']) for _ in range(B)]
        cls.append((alpha,lets))
    return A,act,cls
def inside(pat,x): return all(p=='*' or p==c for p,c in zip(pat,x))
def patterns(N,B,A,act,cls):
    P=[]
    for a in A:
        for g in GAM:
            P.append(''.join(a)+''.join(g if j==act[a] else '111' for j in range(B)))
    for alpha,lets in cls:
        P.append(alpha+''.join(T[l] for l in lets))
    return P
def hit_number(P,m):
    pts=[''.join(x) for x in itertools.product('01',repeat=m)]
    cover=[[i+1 for i,x in enumerate(pts) if inside(p,x)] for p in P]
    lo=1
    for k in range(1,len(pts)+1):
        cnf=CNF(from_clauses=cover)
        card=CardEnc.atmost(lits=list(range(1,len(pts)+1)),bound=k,top_id=len(pts),encoding=EncType.seqcounter)
        cnf.extend(card.clauses)
        with Solver(name='g4',bootstrap_with=cnf.clauses) as s:
            if s.solve(): return k
def tau_formula(N,B,A,act,cls):
    best=None
    idx={a:i for i,a in enumerate(A)}
    for sig in itertools.product([0,1],repeat=len(A)):
        spans=[]
        for alpha,lets in cls:
            span=[a for a in A if inside(alpha,a)]
            sat=False
            for c in span:
                l=lets[act[c]]
                if l=='S' or (l=='T0' and sig[idx[c]]==0) or (l=='T1' and sig[idx[c]]==1): sat=True
            if not sat: spans.append(set(span))
        # min transversal
        t=0
        if spans:
            for k in range(1,len(A)+1):
                if any(all(set(W)&s for s in spans) for W in itertools.combinations(A,k)): t=k;break
        best=t if best is None else min(best,t)
    return 2*len(A)+best, best
if __name__=='__main__':
    N,B,nc,seed,trials,ml2,hs=map(int,sys.argv[1:8])
    rng=random.Random(seed); bad=0; mx=0
    for tr in range(trials):
        A,act,cls=instance(N,B,nc,rng,bool(ml2),bool(hs))
        P=patterns(N,B,A,act,cls)
        h=hit_number(P,N+3*B); f,t=tau_formula(N,B,A,act,cls)
        mx=max(mx,t/len(A))
        print(tr,'h',h,'2A+tau',f,'mu',t/len(A),'OK' if h==f else 'MISMATCH',flush=True)
        bad+=(h!=f)
    print('mismatches',bad,'max mu',mx)
