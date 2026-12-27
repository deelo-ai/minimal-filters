n=4
F=[['0','01','012'],['0','02','023'],['0','03','013'],['1','12'],['2','23'],['3','13'],['123'],['0123']]
M=[frozenset(frozenset(int(c) for c in S) for S in K) for K in F]
import itertools
V=range(n)
allD=[frozenset(c) for k in range(1,n+1) for c in itertools.combinations(V,k)]
ok=all(any(S in K for K in M) for S in allD)
for K in M:
    L=sorted(K,key=len); assert all(L[i]<L[i+1] for i in range(len(L)-1))
    for D in allD:
        R=frozenset(S&D for S in K)-{frozenset()}
        if not any(R<=K2 for K2 in M): ok=False; print("fail",K,D)
print("valid",ok,"size",len(M),"phi",sum(min(len(K),2) for K in M))
