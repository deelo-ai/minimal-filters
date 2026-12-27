"""Independent exact R1 solver over RAW nondeterministic filters (no Lemma S, no families).
Variables: init[v], edge[u,a,v], colour[v,c] (v gets exactly one colour; single colour is WLOG under
union semantics since shrinking c'(v) to a singleton preserves R1).  CEGAR: candidate F' is checked by
exact BFS over pairs (q, V'(s)); a violating string s in L(F) is encoded exactly (reach vars along s)."""
import itertools
from pysat.solvers import Cadical153 as Solver

def check(F, k, init, E, colv):
    q0, delta, col, letters = F
    start = (q0, frozenset(init)); par = {start: None}; st=[start]
    while st:
        cur = st.pop(0); q, S = cur
        bad = (not S) or any(colv[v] not in col[q] for v in S)
        if bad:
            w=[]; c=cur
            while par[c] is not None: c,a = par[c]; w.append(a)
            return w[::-1]
        for a in letters:
            if (q,a) in delta:
                S2 = frozenset(v for u in S for v in E.get((u,a),()))
                nx=(delta[(q,a)],S2)
                if nx not in par: par[nx]=(cur,a); st.append(nx)
    return None

def raw_le(F, k, maxit=20000):
    q0, delta, col, letters = F
    colours = sorted(set().union(*col.values()), key=str)
    n=[0]
    def nv(): n[0]+=1; return n[0]
    I=[nv() for v in range(k)]
    X={(u,a,v):nv() for u in range(k) for a in letters for v in range(k)}
    Cv={(v,c):nv() for v in range(k) for c in colours}
    s=Solver()
    for v in range(k):
        s.add_clause([Cv[(v,c)] for c in colours])
        for c1,c2 in itertools.combinations(colours,2): s.add_clause([-Cv[(v,c1)],-Cv[(v,c2)]])
    s.add_clause(I)
    # sound symmetry breaking: vertices sorted by colour index (any NFA can be relabelled so)
    for v in range(k-1):
        for ci,c in enumerate(colours):
            s.add_clause([-Cv[(v+1,c)]]+[Cv[(v,c2)] for c2 in colours[:ci+1]])
    it=0
    while True:
        if not s.solve(): return False, it
        m=set(l for l in s.get_model() if l>0)
        init=[v for v in range(k) if I[v] in m]
        E={}
        for (u,a,v),x in X.items():
            if x in m: E.setdefault((u,a),[]).append(v)
        colv={v:c for (v,c),x in Cv.items() if x in m}
        w=check(F,k,init,E,colv)
        if w is None: return True, it
        it+=1
        if it>maxit: raise RuntimeError
        # encode string w: reach vars; at each prefix, reached v must have colour in col[q]; final nonempty
        q=q0; R=list(I)
        def colcons(R,q):
            for v in range(k):
                s.add_clause([-R[v]]+[Cv[(v,c)] for c in colours if c in col[q]])
        colcons(R,q)
        for a in w:
            q=delta[(q,a)]; R2=[]
            for v in range(k):
                r=nv(); ts=[]
                for u in range(k):
                    t=nv(); s.add_clause([-t,R[u]]); s.add_clause([-t,X[(u,a,v)]]); s.add_clause([t,-R[u],-X[(u,a,v)]]); ts.append(t)
                s.add_clause([-r]+ts)
                for t in ts: s.add_clause([r,-t])
                R2.append(r)
            R=R2; colcons(R,q)
        s.add_clause(R)
