import sys, random, time
exec(open('fuzz.py').read().split("def main")[0])
seed0,it=int(sys.argv[1]),int(sys.argv[2])
rng=random.Random(999000+seed0*1000+it)
n=rng.randint(6,16); A=rng.randint(2,3); NC=rng.randint(3,5)
succ=[[set(rng.sample(range(n), rng.choices([0,1,2],[1,8,1])[0])) for v in range(n)] for a in range(A)]
col=[set(rng.sample(range(NC),1 if rng.random()<0.85 else 2)) for _ in range(n)]
init=set(rng.sample(range(n),rng.randint(1,3)))
for cfg in [dict(), dict(det_budget=0, seed=4), dict(symmetry='bfs', det_budget=0, seed=8, verifier='antichain')]:
    t=time.time(); r=solve(bf=tobf(n,A,NC,succ,col,init), time_limit=60, **cfg); print(cfg, r.min, r.lb, r.ub, round(time.time()-t,2), flush=True)
