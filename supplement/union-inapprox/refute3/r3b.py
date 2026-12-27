import random, itertools, sys
import r3
def table_nfa(l,L,acc,rng,noise):
    # states: ('v',p) prefixes, ('x',v,p); deterministic; plus optional random noise states (cyclic, #-anywhere)
    st={}; D={}
    def s(n):
        if n not in st: st[n]=len(st)
        return st[n]
    s(('v',''))
    for n in range(l):
        for p in itertools.product('01',repeat=n):
            p=''.join(p)
            for b in '01': D.setdefault((s(('v',p)),b),set()).add(s(('v',p+b)))
    for v in itertools.product('01',repeat=l):
        v=''.join(v); D.setdefault((s(('v',v)),'#'),set()).add(s(('x',v,'')))
        for n in range(L):
            for p in itertools.product('01',repeat=n):
                p=''.join(p)
                for b in '01': D.setdefault((s(('x',v,p)),b),set()).add(s(('x',v,p+b)))
    F={s(('x',v,x)) for (v,x) in acc}
    I={0}
    nz=[s(('n',i)) for i in range(noise)]
    if nz:
        I.add(nz[0])
        allq=list(st.values())
        for q in nz:
            for c in '01#':
                for p in nz:
                    if rng.random()<0.35: D.setdefault((q,c),set()).add(p)
        if rng.random()<0.5: F.add(rng.choice(nz))
    Q=list(st.values())
    for q in Q:
        for c in '01#': D.setdefault((q,c),set())
    return (Q,I,D,F)
def rand_box2(rng):
    while True:
        l=rng.choice([1,2]); L=rng.choice([1,2]); r=rng.choice([2,3])
        U=[''.join(t) for t in itertools.product('01',repeat=l)]
        X=[''.join(t) for t in itertools.product('01',repeat=L)]
        Tb={(v,x):set(rng.sample(range(r),rng.choice([1,1,2]))) for v in U for x in X}
        Ns=[table_nfa(l,L,[(v,x) for (v,x) in Tb if K in Tb[(v,x)]],rng,rng.choice([0,0,2])) for K in range(r)]
        U,X,A=r3.table(Ns,l,L)
        if all(A[k] for k in A):
            tc,_=r3.tau_partition(U,X,A)
            if tc>=2: return l,L,Ns,U,X,A
r3.rand_box=rand_box2
seed=int(sys.argv[1]); n=int(sys.argv[2]); kmax=int(sys.argv[3]); exact=sys.argv[4]=='exact'
rng=random.Random(seed); stats={}
for it in range(n):
    l,L,Ns,U,X,A=rand_box2(rng); k=rng.randint(1,kmax); r=len(Ns)
    V,col,E,init,lam=r3.buildG(l,L,Ns,k)
    Dl,T,C=r3.determinize(col,E,init)
    tc,g=r3.tau_partition(U,X,A)
    ok=r3.check_sim(l,L,k,lam,r,U,X,A,g,tc,Dl,T,C)
    if not ok[0]: print('SIM FAIL',it,ok); stats['simfail']=stats.get('simfail',0)+1; continue
    yb=r3.Yb(l,L,k,r,tc,lam); assert ok[1]<=yb
    tp=r3.tau_power(U,X,A,k) if len(U)**k<=16 else None
    line=dict(it=it,l=l,L=L,k=k,r=r,tau=tc,tauk=tp,V=len(V),D=len(Dl),sim=ok[1],Yb=yb)
    if exact and tp is not None and len(Dl)<=80 and ok[1]<=22:
        m=r3.exact_m(len(Dl),T,C,tp,ok[1]); line['m']=m
        assert m is not None and m>=tp, line
        # also: UNSAT at tp-1 is implied by starting at tp? check explicitly
        if tp>1: assert not r3.sat_sim(len(Dl),T,C,tp-1)
        stats['exact']=stats.get('exact',0)+1
    print(line,flush=True); stats['ok']=stats.get('ok',0)+1
print('STATS',stats)
