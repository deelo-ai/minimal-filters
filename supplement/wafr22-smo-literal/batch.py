import random, sys, io, contextlib
from check_red import main
random.seed(int(sys.argv[1]))
nT=int(sys.argv[2]); n=int(sys.argv[3]); reps=int(sys.argv[4])
T=list(range(1,nT+1))
pairs=[(a,b) for a in T for b in T]
agree=0
for r in range(reps):
    H={p for p in pairs if random.random()<0.45}
    Vr={p for p in pairs if random.random()<0.45}
    t0=random.choice(T)
    buf=io.StringIO()
    with contextlib.redirect_stdout(buf):
        sat,ntil=main(T,H,Vr,t0,n)
    ok = (sat == (ntil>0))
    agree+=ok
    print(r, "H",sorted(H),"V",sorted(Vr),"t0",t0,"tilings",ntil,"SAT",sat,"agree",ok, flush=True)
print("agree",agree,"/",reps)
