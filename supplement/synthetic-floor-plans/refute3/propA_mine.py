# Independent check of Prop A on random ARBITRARY corridor graphs (not ring/line).
import random, itertools, sys
def check(nseg, edges, P):
    # regions: segments 0..nseg-1, offices ('o',p)
    T={'c':{}, 'o':{}}
    def add(y,u,v): T[y].setdefault(u,set()).add(v)
    for u,v in edges: add('c',u,v); add('c',v,u)
    for p in P: add('o',p,('o',p)); add('o',('o',p),p)
    V0=frozenset(list(range(nseg))+[('o',p) for p in P])
    pairs=[(a,b) for a,b in edges if a!=b and a in P and b in P]
    if not pairs: return None
    a,b=pairs[0]; out={0:a,1:('o',a)}
    seen=set(); st=[(V0,0)]
    while st:
        S,q=st.pop()
        if (S,q) in seen: continue
        seen.add((S,q))
        if out[q] not in S: return ('FAIL',S,q)
        for y in 'co':
            S2=frozenset(w for s in S for w in T[y].get(s,()))
            if not S2: continue
            q2=0 if y=='c' else 1-q
            st.append((S2,q2))
    # lower bound: V(c) and V(co) disjoint
    Vc=frozenset(w for s in V0 for w in T['c'].get(s,()))
    Vco=frozenset(w for s in Vc for w in T['o'].get(s,()))
    assert Vc and Vco and not (Vc & Vco)
    return 'ok'
random.seed(int(sys.argv[1]) if len(sys.argv)>1 else 0)
cnt={'ok':0,'nopair':0,'fail':0}
for t in range(3000):
    n=random.randint(2,14)
    m=random.randint(1,3*n)
    edges=[(random.randrange(n),random.randrange(n)) for _ in range(m)]  # self-loops, multi-edges allowed
    P=set(x for x in range(n) if random.random()<random.random())
    r=check(n,edges,P)
    if r is None: cnt['nopair']+=1
    elif r=='ok': cnt['ok']+=1
    else: cnt['fail']+=1; print(r, n, edges, P)
print(cnt)
