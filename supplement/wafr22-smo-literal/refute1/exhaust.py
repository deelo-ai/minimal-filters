import itertools, sys
from myspec import tileable
from pinned import solve
T=[1,2]; pairs=[(a,b) for a in T for b in T]; subs=[set(c) for r in range(5) for c in itertools.combinations(pairs,r)]
n=int(sys.argv[1]); tot=ag=yes=0
for H in subs:
  for Vr in subs:
    for t0 in T:
      sat,k=solve(T,H,Vr,t0,n); til=tileable(T,H,Vr,t0,n); tot+=1; ag+=(sat==til); yes+=til
      if sat!=til: print("DISAGREE",H,Vr,t0,sat,til,flush=True)
print("n",n,"total",tot,"agree",ag,"yes",yes)
