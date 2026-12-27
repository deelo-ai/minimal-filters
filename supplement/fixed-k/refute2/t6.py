import sys,random,time
import core
from core import *; from cons import *; from comp import *
# reach that does not expand info states containing the all-colour self-looping sink J
def reachJ(F):
    V0,trans,col,Y=F
    s0=frozenset(V0); seen={s0}; st=[s0]; E={}
    while st:
        S=st.pop()
        if 'J' in S: continue
        for y in Y:
            T=post(trans,S,y)
            if T:
                if 'J' in T: T=frozenset(['J'])   # J-containing states are free: collapse (sound: C=all, closed)
                E[(S,y)]=T
                if T not in seen: seen.add(T); st.append(T)
    E.update({(frozenset(['J']),y):frozenset(['J']) for y in Y})
    return s0,seen,E
rng=random.Random(int(sys.argv[1])); T=int(sys.argv[2]); bad=0; done=0; tl={}; t0=time.time(); rs={}
for t in range(T):
    if time.time()-t0>200: break
    n=rng.randint(2,7); Y=['a','b','c'][:rng.randint(1,3)]
    cols=[frozenset(x) for x in ([1],[2],[1,2])]
    col={v:rng.choice(cols) for v in range(n)}
    trans={(v,y):frozenset([rng.randrange(n)]) for v in range(n) for y in Y if rng.random()<.6}
    F=({0},trans,col,Y)
    Ft,r,kap=compress(F,greedy_6a)
    if len(Ft[2])>150: continue
    rs[r]=rs.get(r,0)+1
    s0,R,E=reachJ(Ft)
    okB=all(('J' in S) or any(S==kap[v] for v in kap) for S in R)
    orig=core.reach; core.reach=reachJ; m2=minF(Ft); core.reach=orig
    m1=minF(F); done+=1; tl[m1]=tl.get(m1,0)+1
    if not okB or m1!=m2: bad+=1; print('FAIL',F,m1,m2,okB)
print('compression with Lemma-6a greedy codes:',done,'instances bad',bad,'mins',tl,'r dist',rs)
