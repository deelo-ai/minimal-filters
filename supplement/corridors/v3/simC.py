# Direct check of Theorem C's explicit estimator by product BFS on random corridor filters:
# letters = random monotone partial functions (incl. moves with wall-stop/crash, docking, region sensors),
# random V0, random colour sets.  The estimator: state A (0 in A), A -> f(A∩dom) ∪ {0}, output any colour of max A.
import random, sys
random.seed(int(sys.argv[1])); trials=int(sys.argv[2])
def rand_monotone(n):
    kind=random.random()
    if kind<0.2: return {x:x+1 for x in range(n-1)}                       # step right, crash at wall
    if kind<0.3: return {x:min(x+1,n-1) for x in range(n)}                 # step right, wall-stop
    if kind<0.4: return {x:max(x-1,0) for x in range(n)}                   # step left, wall-stop
    if kind<0.5: D=[x for x in range(n) if random.random()<0.5]; return {x:x for x in D}  # sensor "in D"
    dom=sorted(x for x in range(n) if random.random()<0.7)
    vals=sorted(random.randrange(n) for _ in dom)
    return dict(zip(dom,vals))
bad=0; checked=0
for t in range(trials):
    n=random.randint(1,7)
    L=[rand_monotone(n) for _ in range(random.randint(1,4))]
    cols=[frozenset(random.sample(range(3),random.randint(1,2))) for _ in range(n)]
    V0=frozenset(x for x in range(n) if random.random()<0.6) or frozenset([random.randrange(n)])
    A0=V0|{0}
    out=lambda A: min(cols[max(A)])      # deterministic choice of a colour of max A
    seen={(V0,A0)}; st=[(V0,A0)]
    while st:
        B,A=st.pop(); checked+=1
        if out(A) not in set().union(*[cols[v] for v in B]): bad+=1; break
        for f in L:
            B2=frozenset(f[x] for x in B if x in f)
            if not B2: continue
            A2=frozenset(f[x] for x in A if x in f)|{0}
            if (B2,A2) not in seen: seen.add((B2,A2)); st.append((B2,A2))
print('trials',trials,'product states checked',checked,'violations',bad)
