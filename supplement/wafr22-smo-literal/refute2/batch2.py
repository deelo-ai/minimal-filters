"""n=2 batch: picks 'hard' instances: tileable at n=1 but not n=2 (NO), and random YES at n=2."""
import sys, random, runsat, spec as SP
seed,nT,want=map(int,sys.argv[1:4]); random.seed(seed)
T=list(range(1,nT+1)); pairs=[(a,b) for a in T for b in T]
cnt={'NO':0,'YES':0}; agree=0; tot=0
while min(cnt.values())<want:
    H=[p for p in pairs if random.random()<.5]; Vr=[p for p in pairs if random.random()<.5]; t0=random.choice(T)
    y1=SP.Tiling(T,H,Vr,t0,1).tileable(); y2=SP.Tiling(T,H,Vr,t0,2).tileable()
    if y2: lab='YES'
    elif y1: lab='NO'
    else: continue
    if cnt[lab]>=want: continue
    cnt[lab]+=1
    res=runsat.run(T,H,Vr,t0,2)
    tot+=1; agree+= res[0]==res[1]
    print(lab,'H',H,'V',Vr,'t0',t0,'tileable',res[0],'SAT',res[1],'fool',res[2],'k',res[3],res[4],'s',flush=True)
print('agree',agree,'/',tot)
