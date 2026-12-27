import random, sys, compare, run2, spec as SP
random.seed(int(sys.argv[1])); T=[1,2]; pairs=[(a,b) for a in T for b in T]
print('compare n=3 checkerboard', compare.check(T,[(1,2),(2,1)],[(1,2),(2,1)],1,3)[:5], flush=True)
done={True:0,False:0}
while min(done.values())<2:
    H=[p for p in pairs if random.random()<.5]; Vr=[p for p in pairs if random.random()<.5]; t0=random.choice(T)
    y3=SP.Tiling(T,H,Vr,t0,3).tileable(); y2=SP.Tiling(T,H,Vr,t0,2).tileable()
    if not y3 and not y2: continue
    if done[y3]>=2: continue
    done[y3]+=1
    print('cmp',compare.check(T,H,Vr,t0,3)[1:5],flush=True)
    print('H',H,'V',Vr,'t0',t0,run2.run(T,H,Vr,t0,3),flush=True)
