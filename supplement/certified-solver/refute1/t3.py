import sys, random, time
exec(open('fuzz.py').read().split("def main")[0])
seed0,it=int(sys.argv[1]),int(sys.argv[2]); rng = random.Random(seed0*100000+it)
g = gen(rng); n,A,NC,succ,col,init=g
print(g)
cfg=eval(sys.argv[3]); 
t=time.time(); r = solve(bf=tobf(*g), time_limit=float(sys.argv[4]), log=lambda m: print(round(time.time()-t,2), m, flush=True), **cfg); print(' solve', r.min, r.lb, r.ub, r.sample, r.discovered, r.iterations, r.refinements, round(time.time()-t,2), flush=True)
