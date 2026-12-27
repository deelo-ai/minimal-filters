"""Union-find fold baseline (used by certified-solver/runner.py, method "fold").

Folds an SSO filter without a subset construction: merge the initial states, then repeatedly merge the
successors of one class on one symbol. The result is a deterministic filter that output-simulates F iff
every class keeps a common colour; fold() returns None otherwise. Time is about linear.
(Copied from the check scripts of the internal review of the earlier version; only fold() is kept.)
"""
from collections import deque
from filters import Filter


def fold(F):
    par={v:v for v in F.V}
    def find(x):
        while par[x]!=x: par[x]=par[par[x]]; x=par[x]
        return x
    succ={v:{} for v in F.V}
    q=deque()
    for v in F.V:
        for a in F.enabled(v):
            L=list(F.succ(v,a)); succ[v][a]=L[0]
            q.extend((L[0],w) for w in L[1:])
    V0=list(F.V0); q.extend((V0[0],w) for w in V0[1:])
    while q:
        x,y=q.popleft(); x,y=find(x),find(y)
        if x==y: continue
        par[y]=x
        for a,t in succ[y].items():
            if a in succ[x]: q.append((succ[x][a],t))
            else: succ[x][a]=t
    col={}
    for v in F.V:
        r=find(v); col[r]=col.get(r,set(F.c[v]))&F.c[v]
    if any(not c for c in col.values()): return None
    seen=set(); st=[find(V0[0])]; tr=[]
    while st:
        x=st.pop()
        if x in seen: continue
        seen.add(x)
        for a,t in succ[x].items(): tr.append((x,a,find(t))); st.append(find(t))
    return Filter.from_transitions(tr,[find(V0[0])],{x:col[x] for x in seen},states=seen,observations=F.Y,colour_set=F.C)
