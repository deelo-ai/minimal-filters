# Lemma 4.1 (A): run-count-vector exploration decides a(F)<=f; compare with brute force over strings up to length L.
import random, itertools
def rc_test(V,Y,tr,V0,f):
    start=tuple(1 if v in V0 else 0 for v in range(V))
    if sum(start)>f: return False
    seen={start}; st=[start]
    while st:
        N=st.pop()
        for y in range(Y):
            M=[0]*V
            for v in range(V):
                if N[v]:
                    for v2 in tr.get((v,y),()): M[v2]+=N[v]
            M=tuple(M)
            if sum(M)>f: return False
            if M not in seen: seen.add(M); st.append(M)
    return True
def brute_amb(V,Y,tr,V0,L):
    best=0; cur={tuple(1 if v in V0 else 0 for v in range(V))}
    for _ in range(L+1):
        best=max(best,max(sum(N) for N in cur)); nxt=set()
        for N in cur:
            for y in range(Y):
                M=[0]*V
                for v in range(V):
                    for v2 in tr.get((v,y),()): M[v2]+=N[v]
                nxt.add(tuple(M))
        cur=nxt
    return best
rng=random.Random(1); bad=0; tot=0
for it in range(400):
    V=rng.randint(1,4); Y=rng.randint(1,2); p=rng.choice([0.15,0.3,0.45])
    tr={}
    for v in range(V):
        for y in range(Y):
            s=tuple(v2 for v2 in range(V) if rng.random()<p)
            if s: tr[(v,y)]=s
    V0=set(v for v in range(V) if rng.random()<0.5) or {0}
    a20=brute_amb(V,Y,tr,V0,8); a40=brute_amb(V,Y,tr,V0,16)
    finite = (a20==a40)   # heuristic: stabilised
    for f in range(0,8):
        r=rc_test(V,Y,tr,V0,f); tot+=1
        if finite and r != (a40<=f): bad+=1; print('MISMATCH',V,Y,tr,V0,f,a40,r)
        if not finite and a40<=f and not r: pass
        if r and a40>f: bad+=1; print('UNSOUND',V,Y,tr,V0,f,a40)
print('tests',tot,'mismatches',bad)
