"""Pinned (by Lemma 5(i) only: |D|=k forces delta(s)=beta(kappa) with s,kappa compatible;
compatibility computed by my own spec.compatible) SAT check min<=k, for |T|=3 n=1 and n=2."""
import sys, random, time
import spec as SP, runsat as RS

def run(T,H,Vr,t0,n,pin=True):
    J=SP.Tiling(T,H,Vr,t0,n); st,tr,out=SP.build_spec(J)
    Ks=RS.fooling_states(J,st,tr); k=RS.k_of(J); assert len(Ks)==k
    t=time.time()
    inc=all(not SP.compatible(tr,out,Ks[i],Ks[j]) for i in range(k) for j in range(i+1,k) if out[Ks[i]]==out[Ks[j]])
    allowed=None
    if pin:
        allowed={s:[q for q,kq in enumerate(Ks) if SP.compatible(tr,out,s,kq)] for s in SP.reachable(st,tr)}
        assert all(allowed.values())
    r,sz=SP.sat_min_stream(st,tr,out,k,sym=Ks,allowed=allowed)
    return J.tileable(),r,inc,k,round(time.time()-t,1),sz

if __name__=='__main__':
    mode=sys.argv[1]; seed=int(sys.argv[2]); reps=int(sys.argv[3]); random.seed(seed)
    if mode=='t3':
        T=[1,2,3]; n=1
    elif mode=='n2':
        T=[1,2]; n=2
    else:
        T=[1,2,3]; n=2
    pairs=[(a,b) for a in T for b in T]; tot=agree=0; cnt={True:0,False:0}
    while tot<reps:
        H=[p for p in pairs if random.random()<.5]; Vr=[p for p in pairs if random.random()<.5]; t0=random.choice(T)
        y=SP.Tiling(T,H,Vr,t0,n).tileable()
        if n==2 and not y and not SP.Tiling(T,H,Vr,t0,1).tileable(): continue  # want 'hard' NO: 2x2 ok, 4x4 not
        if cnt[y]>=(reps+1)//2: continue
        cnt[y]+=1
        res=run(T,H,Vr,t0,n); tot+=1; agree+=res[0]==res[1]
        print('H',H,'V',Vr,'t0',t0,'tileable',res[0],'SAT',res[1],'fool',res[2],'k',res[3],res[4],'s',res[5],flush=True)
    print('agree',agree,'/',tot)
