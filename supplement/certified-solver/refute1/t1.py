import sys, random, time
sys.argv=['x','1','0']
exec(open('fuzz.py').read().split("def main")[0])
for it in range(5):
    rng = random.Random(it)
    g = gen(rng); n,A,NC,succ,col,init=g
    t=time.time(); ref,nd = minimum(n,A,succ,col,init,list(range(NC))); print(it, 'ref',ref,nd, round(time.time()-t,2), flush=True)
    t=time.time(); r = solve(bf=tobf(*g)); print(' solve', r.min, round(time.time()-t,2), flush=True)
