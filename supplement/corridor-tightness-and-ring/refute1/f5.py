from pid import solve, valid
import time
n=5; Ss=list(range(1,32))
for k in (15,16):
    t=time.time(); M=solve(n,Ss,k); print(k, "SAT" if M else "UNSAT", round(time.time()-t,1), valid(n,Ss,M) if M else "",flush=True)
