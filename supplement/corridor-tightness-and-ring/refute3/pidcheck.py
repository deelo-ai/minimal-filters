# Independent checker for PId-valid chain families (sets as frozensets of ints)
import itertools, sys
from pysat.solvers import Solver
from pysat.card import CardEnc, EncType
def subsets(n):
    return [frozenset(c) for r in range(1,n+1) for c in itertools.combinations(range(n),r)]
def is_chain(K):
    L=sorted(K,key=len)
    return all(L[i]<L[i+1] for i in range(len(L)-1))
def restrict(K,D):
    return frozenset(S&D for S in K if S&D)
def valid(M,n,universe=None):
    V=frozenset(range(n))
    U=universe if universe is not None else subsets(n)
    for K in M:
        if not is_chain(K): return False,"notchain"
        if not all(S in set(U) for S in K): return False,"outside"
    for S in U:
        if not any(S in K for K in M): return False,("uncovered",S)
    for K in M:
        for r in range(1,n+1):
            for D in itertools.combinations(range(n),r):
                R=restrict(K,frozenset(D))
                if R and not any(R<=K2 for K2 in M): return False,("notclosed",K,D)
    return True,""
def P(s): return frozenset(int(c) for c in s)
def fam(strs): return [frozenset(P(x) for x in ch.split('<')) for ch in strs]
def maxel(F):
    F=set(F); return [K for K in F if not any(K<K2 for K2 in F)]
def projA(M,y): return [frozenset(S for S in K if y not in S) for K in M if y not in min(K,key=len)]
def projB(M,y): return [frozenset(S-{y} for S in K if S-{y}) for K in M if y in max(K,key=len)]
def minimum_cover(n,U,k):
    # SAT: down-closed restriction-closed family of chains within U, covering U, <=k maximal
    Uset=set(U); chains=[]
    def ext(c):
        chains.append(frozenset(c))
        for S in U:
            if c[-1]<S: ext(c+[S])
    for S in sorted(U,key=len): ext([S])
    idx={c:i+1 for i,c in enumerate(chains)}; top=len(chains); cl=[]; ms=[]
    for c in chains:
        v=idx[c]
        if len(c)==1: cl.append([v])
        else:
            for S in c: cl.append([-v,idx[c-{S}]])
        for r in range(1,n+1):
            for D in itertools.combinations(range(n),r):
                R=restrict(c,frozenset(D))
                if R and R!=c:
                    assert R in idx; cl.append([-v,idx[R]])
        exts=[idx[c|{T}] for T in U if T not in c and (c|{T}) in idx]
        top+=1; ms.append(top); cl.append([-v]+exts+[top])
    e=CardEnc.atmost(ms,bound=k,top_id=top,encoding=EncType.seqcounter)
    with Solver(name='g4',bootstrap_with=cl+e.clauses) as s:
        if not s.solve(): return None
        model=set(x for x in s.get_model() if x>0)
        G=[c for c in chains if idx[c] in model]
        return maxel(G)
if __name__=='__main__':
    # (i)
    M=fam(['0<01<012','0<02<023','0<03<013','1<12','2<23','3<13','123','0123'])
    print("(i) valid",valid(M,4),"count",len(M),"phi",sum(min(len(K),2) for K in M))
    # Lemma Y n=3 counterexample
    M3=fam(['2<12','1<01','0<02','012'])
    print("n3 valid",valid(M3,3))
    for y in range(3):
        a=maxel(projA(M3,y)); b=maxel(projB(M3,y))
        print(" y",y,"|M|",len(M3),"|maxA|",len(a),"|maxB|",len(b),"LemmaY holds",len(M3)>=len(a)+len(b))
    # (ii) hereditary
    U=[S for S in subsets(4) if S not in (P('123'),P('0123'))]
    print("(ii) |S|",len(U))
    for k in (5,6):
        R=minimum_cover(4,U,k)
        print(" k",k,"->",None if R is None else [sorted(''.join(map(str,sorted(S))) for S in K) for K in R])
        if R: print("  independent validity",valid(R,4,U),len(R))
