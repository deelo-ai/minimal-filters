"""Random tiny DISJOINT-SEP instances: kappa (cell colouring), closed-cover min (Lemma 2.1 SAT),
and brute-force min complete DFA (enumeration, no cell lemma). Checks kappa<=min and closed-cover==bruteforce.
usage: python3 rand_bruteforce.py SEED TRIALS"""
import sys, random, itertools
from indep_check import cells, bad, kappa, minsep_closed_cover

def brute(T, alph, I, F1, F0, kmax=4):
    for k in range(1,kmax+1):
        for delta in itertools.product(range(k), repeat=k*len(alph)):
            d={(q,a):delta[q*len(alph)+ai] for q in range(k) for ai,a in enumerate(alph)}
            for accmask in range(1<<k):
                # product reachability (dfa state, nfa state)
                start={(0,v) for v in I}; seen=set(start); st=list(start); ok=True
                while st and ok:
                    q,v=st.pop()
                    acc=(accmask>>q)&1
                    if (v in F1 and not acc) or (v in F0 and acc): ok=False; break
                    for a in alph:
                        for w in T.get((v,a),()):
                            p=(d[(q,a)],w)
                            if p not in seen: seen.add(p); st.append(p)
                if ok: return k
    return None

seed,trials=int(sys.argv[1]),int(sys.argv[2]); rng=random.Random(seed)
stats={}; done=0
while done<trials:
    n=rng.randint(3,6); alph=[0,1]
    T={}
    for u in range(n):
        for a in alph:
            S={v for v in range(n) if rng.random()<0.3}
            if S: T[(u,a)]=S
    I=frozenset([0]); F1={n-1}; F0={n-2} if rng.random()<0.5 else {n-2,n-3}
    C=cells(T,alph,I)
    if any(S&F1 and S&F0 for S in C): continue
    R=set().union(*C); B=bad(T,alph,set(range(n)),F1,F0)
    kap=kappa(C,B); cc=minsep_closed_cover(T,alph,I,R,B,1); bf=brute(T,alph,I,F1,F0)
    if bf is None: continue
    assert kap<=cc, (T,kap,cc)
    assert cc==bf, (T,F1,F0,cc,bf)
    stats[(kap,bf)]=stats.get((kap,bf),0)+1; done+=1
print(stats, "all ok: kappa<=min, closed-cover==bruteforce")
