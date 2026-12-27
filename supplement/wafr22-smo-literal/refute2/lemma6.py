"""Independent test of Lemma 6: min(F^(2)) = min(F)+1 for random SSO vertex-single-output F."""
import random, sys, itertools
from collections import deque
import spec as SP

def det(V0, succ, Y):
    st=frozenset(V0); seen={st:None}; dq=deque([st]); tr={}
    while dq:
        S=dq.popleft(); tr[S]={}
        for y in Y:
            T=frozenset(w for v in S for w in succ.get((v,y),()))
            if T:
                tr[S][y]=T
                if T not in seen: seen[T]=None; dq.append(T)
    return st,tr

def randF(nv,Y,p,ncol):
    succ={}
    for v in range(nv):
        for y in Y:
            ts=[w for w in range(nv) if random.random()<p]
            if ts: succ[(v,y)]=ts
    if MODE=='dfa':
        succ={}
        for v in range(nv):
            for y in Y:
                if random.random()<.75: succ[(v,y)]=[random.randrange(nv)]
    V0=[0] if (MODE=='dfa' or random.random()<.5) else [0,1]
    st,tr=det(V0,succ,Y)
    # union-find vertices co-occurring
    par=list(range(nv))
    def f(a):
        while par[a]!=a: par[a]=par[par[a]]; a=par[a]
        return a
    for S in tr:
        S=list(S)
        for a in S[1:]: par[f(a)]=f(S[0])
    roots=sorted({f(v) for v in range(nv)})
    cmap={r:random.randrange(ncol) for r in roots}
    col={v:cmap[f(v)] for v in range(nv)}
    if MODE=='dfa': col={v:random.randrange(ncol) for v in range(nv)}
    return V0,succ,col,st,tr

def minimum(st,tr,out,cap=12):
    for k in range(1,cap+1):
        if SP.sat_min(st,tr,out,k)[0]: return k
    return None

def main(seed,reps):
    random.seed(seed); bad=0
    for i in range(reps):
        nv=random.randint(4,8); Y=['a','b'][:random.randint(1,2)]+(['c'] if random.random()<.3 else [])
        ncol=random.randint(2,4)
        V0,succ,col,st,tr=randF(nv,Y,0.22,ncol)
        out={S:col[next(iter(S))] for S in tr}
        assert all(len({col[v] for v in S})==1 for S in tr)
        m1=minimum(st,tr,out)
        cols=sorted(set(col.values())); L=max(1,(len(cols)).bit_length())
        code={c:format(j+1,'0%db'%L) for j,c in enumerate(cols)}
        # F^(2)
        succ2={k:list(v) for k,v in succ.items()}
        Y2=Y+['psi%d'%j for j in range(L)]
        for v in range(nv):
            for j in range(L): succ2[(v,'psi%d'%j)]=['S'+code[col[v]][j]]
        col2={v:0 for v in range(nv)}; col2['S0']=0; col2['S1']=1
        st2,tr2=det(V0,succ2,Y2)
        assert all(len({col2[v] for v in S})==1 for S in tr2), 'not SSO'
        out2={S:col2[next(iter(S))] for S in tr2}
        m2=minimum(st2,tr2,out2)
        ok = m2==m1+1; bad+= not ok
        print(i,'|V|',nv,'|Y|',len(Y),'|C|',len(cols),'|Det|',len(tr),'min F',m1,'min F2',m2,'ok',ok,flush=True)
    print('violations',bad)
MODE=sys.argv[3]
main(int(sys.argv[1]),int(sys.argv[2]))
