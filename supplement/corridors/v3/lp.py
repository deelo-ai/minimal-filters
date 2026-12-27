import sys, itertools, numpy as np
from scipy.optimize import linprog
from scipy.sparse import lil_matrix
n=int(sys.argv[1]); FULL=(1<<n)-1
P=list(range(1,1<<n))
chains=[]
def ext(c):
    chains.append(frozenset(c))
    for S in P:
        if S!=c[-1] and (S&c[-1])==c[-1]: ext(c+[S])
for S in P: ext([S])
idx={c:i for i,c in enumerate(chains)}; N=len(chains)
rows=[]; 
def le(coefs):  # sum coef*var <= 0
    rows.append(coefs)
dels=[FULL&~(1<<y) for y in range(n)]
for K in chains:
    i=idx[K]
    if len(K)>1:
        for S in K: le({i:1, idx[K-{S}]:-1})
    for D in dels:
        img=frozenset(S&D for S in K if S&D)
        if img and img!=K: le({i:1, idx[img]:-1})
    exts=[idx[K|{S}] for S in P if S not in K and (K|{S}) in idx]
    d={i:1, N+i:-1}
    for j in exts: d[j]=d.get(j,0)-1
    le(d)
A=lil_matrix((len(rows),2*N))
for r,d in enumerate(rows):
    for j,v in d.items(): A[r,j]=v
b=np.zeros(len(rows))
bounds=[(0,1)]*N+[(0,None)]*N
for S in P: bounds[idx[frozenset([S])]]=(1,1)
c=np.concatenate([np.zeros(N),np.ones(N)])
res=linprog(c,A_ub=A.tocsr(),b_ub=b,bounds=bounds,method='highs')
print(n,'LP value',res.fun)
