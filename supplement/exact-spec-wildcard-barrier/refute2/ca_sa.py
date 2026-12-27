# simulated annealing for binary covering array CA(n;t,k); prints success/failure
import sys, itertools, random, numpy as np, time
n,t,k,secs,seed=map(int,sys.argv[1:6]); rng=np.random.default_rng(seed)
combos=np.array(list(itertools.combinations(range(k),t))); W=1<<np.arange(t)
X=rng.integers(0,2,(n,k))
def counts(X):
    codes=(X[:,combos]*W).sum(2)  # n x C
    C=np.zeros((len(combos),1<<t),int)
    for r in range(n): np.add.at(C,(np.arange(len(combos)),codes[r]),1)
    return C
C=counts(X); miss=(C==0).sum(); T=1.0; t0=time.time(); it=0
colin=[np.where((combos==c).any(1))[0] for c in range(k)]
while miss>0 and time.time()-t0<secs:
    it+=1; r=rng.integers(n); c=rng.integers(k); idx=colin[c]
    old=(X[r,combos[idx]]*W).sum(1); X[r,c]^=1; new=(X[r,combos[idx]]*W).sum(1); X[r,c]^=1
    C2=C[idx].copy(); np.subtract.at(C2,(np.arange(len(idx)),old),1); np.add.at(C2,(np.arange(len(idx)),new),1)
    d=(C2==0).sum()-(C[idx]==0).sum()
    if d<=0 or rng.random()<np.exp(-d/T):
        X[r,c]^=1; C[idx]=C2; miss+=d
    T=max(0.05,T*0.99999)
print(f"n={n} t={t} k={k} missing={miss} iters={it} time={time.time()-t0:.0f}s")
if miss==0:
    assert (counts(X)>0).all(); print("VERIFIED CA"); print("\n".join(''.join(map(str,r)) for r in X))
