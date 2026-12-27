import sys
sys.path.insert(0, '..')
from revnexp2 import *
from collections import Counter
for (fam,m) in [(['*'],1), (['01','1*'],2)]:
  for n in range(1, 12):
    M = min_dfa_of(fam, m); W = build_world(M, n); h, S = min_hitting(fam, m); T=2**(n+1)-1
    Dt, Do, q0, St = build_D(W, S)
    ne=len(W['eps']); Pmax=(m+1)*2**ne + 2**m*(m+1) + 6*m + 7*n + 8
    kinds = Counter(str(X[0]) if isinstance(X, tuple) else str(X) for X in St)
    print(fam, 'n=%d P=%d Pmax=%d' % (n, len(St)-h*T, Pmax), dict(kinds) if n in (3,9) else '')
