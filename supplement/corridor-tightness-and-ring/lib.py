# from-scratch library for PId_n chain families (Lemma 1' form)
import itertools, random
def restrict(K, D):
    return tuple(sorted(set(S & D for S in K if S & D)))
def is_chain(K):
    return all((K[i] & K[i+1]) == K[i] and K[i]!=K[i+1] for i in range(len(K)-1))
class Fam:
    """valid family given by maximal chains (tuples of masks, sorted by size)"""
    def __init__(self, n, maxch):
        self.n=n; self.FULL=(1<<n)-1
        self.mx=[tuple(sorted(K,key=lambda S:(bin(S).count('1'),S))) for K in maxch]
        self.mxs=[frozenset(K) for K in self.mx]
    def covered(self, L):
        L=frozenset(L)
        return any(L<=M for M in self.mxs)
    def valid(self):
        n=self.n
        for S in range(1,1<<n):
            if not self.covered([S]): return False
        for K in self.mx:
            if not is_chain(K): return False
            for x in range(n):
                R=restrict(K, self.FULL & ~(1<<x))
                if R and not self.covered(R): return False
        return True
def sortc(K): return tuple(sorted(K,key=lambda S:(bin(S).count('1'),S)))
def closure_max(n, seeds):
    """maximal elements of the restriction-closure (plus singletons) of seeds"""
    FULL=(1<<n)-1
    allc=set()
    for K in seeds:
        for D in range(1,1<<n):
            R=restrict(K,D)
            if R: allc.add(frozenset(R))
    for S in range(1,1<<n): allc.add(frozenset([S]))
    # maximal
    L=sorted(allc,key=len,reverse=True); mx=[]
    for c in L:
        if not any(c<=m for m in mx): mx.append(c)
    return [sortc(c) for c in mx]
