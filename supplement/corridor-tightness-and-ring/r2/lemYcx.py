# Independent check of the Lemma Y counterexamples (fresh code; does not import lib.py / ab.py).
from itertools import combinations
def parse(fam): return [frozenset(frozenset(int(c) for c in s) for s in K) for K in fam]
def is_chain(K):
    L=sorted(K,key=len); return all(L[i]<L[i+1] for i in range(len(L)-1))
def covered(R,M): return any(R<=K for K in M)
def valid(n,M):
    V=frozenset(range(n))
    subsets=[frozenset(c) for k in range(1,n+1) for c in combinations(range(n),k)]
    if not all(is_chain(K) for K in M): return False
    if not all(covered(frozenset([S]),M) for S in subsets): return False
    for K in M:
        for D in subsets:
            R=frozenset(S&D for S in K if S&D)
            if not covered(R,M): return False
    return True
def maxi(F):
    F=set(F); return [K for K in F if not any(K<L for L in F)]
def AB(M,y):
    A=[frozenset(S for S in K if y not in S) for K in M if y not in min(K,key=len)]
    B=[frozenset(S-{y} for S in K if S!={y}) for K in M if y in max(K,key=len)]
    return maxi(A),maxi(B)
def report(n,fam,name):
    M=parse(fam); assert len(set(M))==len(M)
    v=valid(n,M); mx=len(maxi(M))==len(M)
    s=[(len(a),len(b)) for a,b in (AB(M,y) for y in range(n))]
    print(f"{name}: n={n} |M|={len(M)} valid={v} antichain={mx} (|maxA_y|,|maxB_y|) y=0..{n-1}: {s}; good y exists: {any(a+b<=len(M) for a,b in s)}")
report(3,[['2','12'],['1','01'],['0','02'],['012']],"n=3 cyclic")
report(4,[['0','02'],['1','01'],['2','23'],['12'],['012'],['3','13'],['03'],['013'],['023'],['123'],['0123']],"n=4 size 11")
report(5,[['0','04'],['1','01'],['1','12'],['2','23'],['02'],['012'],['3','03','034'],['3','13','013'],['3','34','134'],['3','0134'],['023'],['123'],['0123'],['4','14','124'],['4','24','234'],['4','34','134'],['4','1234'],['014'],['024'],['0124'],['0234'],['01234']],"n=5 size 22")
