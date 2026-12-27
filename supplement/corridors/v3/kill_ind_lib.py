import random, itertools
class Lib:
    def __init__(s,n): s.n=n; s.FULL=(1<<n)-1
    def restrict(s,K,D): return frozenset(S&D for S in K if S&D)
    def downclose(s,fam):
        out=set()
        for K in fam:
            L=list(K)
            for r in range(1,len(L)+1):
                for c in itertools.combinations(L,r): out.add(frozenset(c))
        return out
    def close(s,seed_chains):
        fam=set(seed_chains)|{frozenset([S]) for S in range(1,s.FULL+1)}
        fam=s.downclose(fam)
        while True:
            new=set()
            for K in fam:
                for D in range(1,s.FULL+1):
                    R=s.restrict(K,D)
                    if R and R not in fam: new.add(R)
            if not new: return fam
            fam|=s.downclose(new)
    def maxin(s,fam,univ):
        return [K for K in fam if not any((K|{S}) in fam for S in univ if S not in K)]
    def maxel(s,fam): return s.maxin(fam,range(1,s.FULL+1))
    def randchain(s):
        n=s.n; perm=list(range(n)); random.shuffle(perm)
        cuts=sorted(random.sample(range(1,n+1),random.randint(1,n)))
        S=0; K=[]; prev=0
        for c in cuts:
            for i in perm[prev:c]: S|=1<<i
            K.append(S); prev=c
        return frozenset(K)
    def AB(s,fam,mx,x):
        bx=1<<x
        univ=[S for S in range(1,s.FULL+1) if not S&bx]
        gnot=set(K for K in fam if not any(S&bx for S in K))
        gx=set(frozenset(S&~bx for S in K if S&~bx) for K in fam if all(S&bx for S in K)); gx.discard(frozenset())
        mnot=set(s.maxin(gnot,univ)); mxx=set(s.maxin(gx,univ))
        A=set();B=set()
        for K in mx:
            lo=frozenset(S for S in K if not S&bx); hi=frozenset(S&~bx for S in K if S&bx and S&~bx)
            if lo in mnot: A.add(K)
            if any(S&bx for S in K) and hi in mxx: B.add(K)
        return A,B,len(mnot),len(mxx)
