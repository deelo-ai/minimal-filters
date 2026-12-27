import sys, random, time, signal
exec(open('fuzz.py').read().split("def main")[0])
from mysat import sat_min
def h(*a): raise TimeoutError
seed0=int(sys.argv[1]); N=int(sys.argv[2]); bad=0; dist={}
for it in range(N):
    rng=random.Random(999000+seed0*1000+it)
    n=rng.randint(6,16); A=rng.randint(2,3); NC=rng.randint(3,5)
    succ=[[set(rng.sample(range(n), rng.choices([0,1,2],[1,8,1])[0])) for v in range(n)] for a in range(A)]
    col=[set(rng.sample(range(NC),1 if rng.random()<0.85 else 2)) for _ in range(n)]
    init=set(rng.sample(range(n),rng.randint(1,3)))
    sets,D,cm=determinise(n,A,succ,col,init)
    if len(sets)>150: continue
    signal.signal(signal.SIGALRM,h); signal.alarm(30)
    try: ref,_=sat_min(n,A,succ,col,init,NC)
    except TimeoutError: continue
    finally: signal.alarm(0)
    dist[ref]=dist.get(ref,0)+1; print("inst",it,ref,len(sets),flush=True)
    for cfg in [dict(), dict(det_budget=0, seed=4), dict(symmetry='bfs', det_budget=0, seed=8, verifier='antichain')]:
        r=solve(bf=tobf(n,A,NC,succ,col,init), time_limit=60, **cfg)
        if r.lb>ref or (r.ub is not None and r.ub<ref) or (r.witness is not None and not mycheck(n,A,succ,col,init,*r.witness)) or (r.optimal and r.min!=ref):
            bad+=1; print("BAD",seed0,it,cfg,r.lb,r.ub,ref,flush=True)
        elif not r.optimal: print("timeout",seed0,it,cfg,r.lb,r.ub,ref,len(sets),flush=True)
print("seed",seed0,"bad",bad,"dist",sorted(dist.items()))
