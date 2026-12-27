import random, itertools
from myspec import tileable
from pinned import solve
random.seed(99); T=[1,2]; pairs=[(a,b) for a in T for b in T]; found=0; ag=0
for H in itertools.chain.from_iterable(itertools.combinations(pairs,r) for r in range(5)):
  for Vr in itertools.chain.from_iterable(itertools.combinations(pairs,r) for r in range(5)):
    for t0 in T:
      if tileable(T,set(H),set(Vr),t0,1) and not tileable(T,set(H),set(Vr),t0,2):
        found+=1; sat,k=solve(T,set(H),set(Vr),t0,2); ag+=(sat==False)
        print("2x2 yes,4x4 no:",H,Vr,t0,"SAT(n=2)",sat,flush=True)
print("found",found,"correct",ag)
