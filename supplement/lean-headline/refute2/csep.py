# Independent brute-force test of Theorem C(i): for single-coloured SSO filters F and k>=2,
# PFDMDec(F,k) <-> SepDec(sepOf F col, k).  Own backtracking DFA search, no Lean code reused.
import random, sys, itertools
def post(F,R,y):
    V,Y,tau,col,V0=F
    return frozenset(w for v in R for w in range(V) if y in tau[v][w])
def reach_sets(F):
    V,Y,tau,col,V0=F
    seen={frozenset(V0)}; st=[frozenset(V0)]
    while st:
        R=st.pop()
        for y in range(Y):
            S=post(F,R,y)
            if S and S not in seen: seen.add(S); st.append(S)
    return seen
def is_sso(F):
    col=F[3]; return all(len({col[v] for v in R})<=1 for R in reach_sets(F))
def search(F,k,mode):
    """mode 'pfdm': partial det filter, outputs; mode 'sep': complete DFA over Y+C letters"""
    V,Y,tau,col,V0=F; C=2
    nl = Y if mode=='pfdm' else Y+C
    def closure(trans):
        # returns (ok, missing (q,letter,R) or None, constraints)
        pairs={(0,frozenset(V0))}; st=list(pairs)
        allow=[{0,1} for _ in range(k)]          # pfdm outputs allowed
        lab={}                                   # sep: state -> required accept label
        while st:
            q,R=st.pop()
            if mode=='pfdm':
                allow[q] &= {col[v] for v in R}
                if not allow[q]: return False,None
            for y in range(Y):
                S=post(F,R,y)
                if not S: continue
                t=trans.get((q,y))
                if t is None: return True,(q,y)
                if (t,S) not in pairs: pairs.add((t,S)); st.append((t,S))
            if mode=='sep':
                for c in range(C):
                    need=set()
                    if any(col[v]==c for v in R): need.add(True)
                    if any(col[v]!=c for v in R): need.add(False)
                    if not need: continue
                    t=trans.get((q,Y+c))
                    if t is None: return True,(q,Y+c)
                    for b in need:
                        if lab.setdefault(t,b)!=b: return False,None
        return True,None
    def rec(trans):
        ok,miss=closure(trans)
        if not ok: return False
        if miss is None: return True
        used=max([0]+[t for t in trans.values()]+[q for q,_ in trans])
        for t in range(min(k,used+2)):   # symmetry breaking: new state = used+1
            trans[miss]=t
            if rec(trans): return True
            del trans[miss]
        return False
    return rec({})
def rand_filter(rng,V,Y,p):
    tau=[[{y for y in range(Y) if rng.random()<p} for w in range(V)] for v in range(V)]
    col=[rng.randrange(2) for _ in range(V)]
    V0=[v for v in range(V) if rng.random()<0.4] or [0]
    return (V,Y,tau,col,V0)
if __name__=='__main__':
    rng=random.Random(int(sys.argv[1]) if len(sys.argv)>1 else 1)
    N=int(sys.argv[2]) if len(sys.argv)>2 else 300
    tested=bad=0; nonsso_diff=0
    for it in range(N*20):
        V=rng.randint(1,5); Y=rng.randint(1,2); F=rand_filter(rng,V,Y,rng.choice([0.1,0.2,0.35]))
        sso=is_sso(F)
        for k in range(1,4):
            a=search(F,k,'pfdm'); b=search(F,k,'sep')
            if sso and k>=2 and a!=b:
                bad+=1; print("COUNTEREXAMPLE",F,k,a,b)
            if (not sso) and a!=b: nonsso_diff+=1
        if sso: tested+=1
        if tested>=N: break
    print("SSO filters tested",tested,"counterexamples",bad,"| non-SSO (k,F) mismatches (not claimed):",nonsso_diff)
