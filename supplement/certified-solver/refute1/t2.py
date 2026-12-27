import sys, random, time
exec(open('fuzz.py').read().split("def main")[0])
it=int(sys.argv[1]); rng = random.Random(it)
g = gen(rng); n,A,NC,succ,col,init=g
print(g)
sets,D,cm=determinise(n,A,succ,col,init); print('det',len(sets), flush=True)
t=time.time(); r = solve(bf=tobf(*g), time_limit=30); print(' solve', r.min, r.lb, r.ub, round(time.time()-t,2), flush=True)
t=time.time(); ref,nd = minimum(n,A,succ,col,init,list(range(NC)), kmax=int(sys.argv[2])); print(it, 'ref',ref,nd, round(time.time()-t,2), flush=True)
