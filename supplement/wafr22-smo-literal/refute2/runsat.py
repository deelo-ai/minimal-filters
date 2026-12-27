import sys, random, time, itertools
import spec as SP

def fooling_states(J,st,tr):
    """own fooling set: spec states of K (as in the md); run strings."""
    N=J.N; K=[]
    for j in range(N+1):
        for p in itertools.product('01',repeat=j): K.append(tuple(p))
    for x in itertools.product('01',repeat=N):
        for Z in J.ent(): K.append(tuple(x)+(Z,))
    z=('0',)*N; t1=J.T[0]
    K+= [('0',('s',1)),('1',('s',1))]+[z+(Z,'?') for Z in J.ent()]
    K+= [z+(('la','h',t1),'rho'), z+(('th',t1),'rho'), z+('nat',('mu','h'),('pi','h',t1),'inv'), z+('nat',('pi','h',t1),'inv')]
    out=[]
    for w in K:
        s=st
        for y in w: s=tr[s][y]
        out.append(s)
    return out

def k_of(J):
    m=len(J.T); return (2**(J.N+1)-1)+2**J.N*(5*m+4)+(5*m+10)

def run(T,H,Vr,t0,n,kdelta=0,fool=True):
    J=SP.Tiling(T,H,Vr,t0,n); st,tr,out=SP.build_spec(J)
    Ks=fooling_states(J,st,tr); k=k_of(J)
    assert len(Ks)==k
    t=time.time()
    inc=all(not SP.compatible(tr,out,Ks[i],Ks[j]) for i in range(k) for j in range(i+1,k))
    t=time.time(); r,sz=SP.sat_min(st,tr,out,k+kdelta,sym=Ks if fool else None)
    return J.tileable(), r, inc, k, round(time.time()-t,1), sz

if __name__=='__main__':
    seed,nT,n,reps=map(int,sys.argv[1:5]); random.seed(seed)
    T=list(range(1,nT+1)); pairs=[(a,b) for a in T for b in T]
    agree=0
    for i in range(reps):
        H=[p for p in pairs if random.random()<.55]; Vr=[p for p in pairs if random.random()<.55]
        t0=random.choice(T)
        res=run(T,H,Vr,t0,n)
        agree+= res[0]==res[1]
        print(i,'H',H,'V',Vr,'t0',t0,'tileable',res[0],'SAT',res[1],'fool-incompat',res[2],'k',res[3],res[4],'s',flush=True)
    print('agree',agree,'/',reps)
