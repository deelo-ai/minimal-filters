# (a) Prop 4.1 counterexample: act = Hamming weight (B=N+1 blocks, DFA-computable) lets a clause whose span is the
#     WHOLE cube single out the two antipodal corners 0^N and 1^N. Check W1 still holds exactly (all points).
# (b) mu-cap: instance with only 2-literal clauses attaining mu=1/2 (h=2.5A), and random search confirming
#     mu <= 1/(dmin+1) (dmin = least span dimension) on CSP side.
import itertools, random
from indep_check import build, hit_number, csp_side
N=2; B=N+1
addrs=list(itertools.product([0,1],repeat=N)); act={a:sum(a) for a in addrs}
# clause: span ** ; letter T0 on block 0 (address 00), T1 on block 2 (address 11), BOT on block 1 (01,10)
cl=[('**',['T0','BOT','T1']),('**',['T1','BOT','T0']),('**',['T1','BOT','T1']),('**',['T0','BOT','T0'])]
pats=build(N,B,act,cl); h=hit_number(pats,N+3*B); rhs,tau,sem=csp_side(N,B,act,cl)
print("(a) antipodal clauses via weight-act: h=",h,"2A+tau=",rhs,"semantics:",[(sorted(s),sorted(l)) for s,l in sem])
# (b) mu = 1/2 with 2-literal clauses: act(a)=a_1, B=2; on every edge in coordinate 1 all 4 two-literal clauses
N=2;B=2; addrs=list(itertools.product([0,1],repeat=N)); act={a:a[0] for a in addrs}
cl=[]
for rest in ['0','1']:
    for l0 in ['T0','T1']:
        for l1 in ['T0','T1']:
            cl.append(('*'+rest,[l0,l1]))
pats=build(N,B,act,cl); m=N+3*B
h=hit_number(pats,m); lp=hit_number(pats,m,lp=True); rhs,tau,sem=csp_side(N,B,act,cl)
print("(b) 2-literal unsat edges: A=4 h=",h,"2A+tau=",rhs,"tau*=",lp,"mu=",tau/4,"ratio=",h/lp)
# (c) random CSP-side search for mu > 1/(dmin+1)
rng=random.Random(7); worst=0
N=3; addrs=list(itertools.product([0,1],repeat=N)); A=8
for it in range(3000):
    B=rng.randint(1,4); act={a:rng.randrange(B) for a in addrs}
    k=rng.randint(1,12); cls=[]
    for _ in range(k):
        alpha=''.join(rng.choice('01*') for _ in range(N))
        cls.append((alpha,[rng.choice(['T0','T1','BOT']) for _ in range(B)]))
    rhs,tau,sem=csp_side(N,B,act,cls)
    if not sem: continue
    dmin=min((len(s).bit_length()-1) for s,_ in sem)
    if tau/A>1/(dmin+1)+1e-9: print("VIOLATION",cls); break
    if dmin>=1: worst=max(worst,tau/A)
print("(c) 3000 random N=3 instances: no mu > 1/(dmin+1); max mu with dmin>=1:",worst)
