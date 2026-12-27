# Independent re-implementation of F_N (sso-upper Sec. 3) from the text, for a layered DFA N.
import itertools, random
from collections import defaultdict

def random_family(m, rng, density):
    pats = [p for p in itertools.product('01*', repeat=m) if rng.random() < density]
    if not pats: pats=[tuple(rng.choice('01*') for _ in range(m))]
    return sorted(set(pats))

def min_layered_dfa(fam, m):
    """minimal (partial) layered DFA for a finite set of length-m words; states merged by right language."""
    # states at level t identified by residual sets
    fam=set(fam)
    levels=[]
    # residual of prefix w: frozenset of suffixes
    res_id={}
    states=[]  # (level, residual)
    def sid(t,R):
        key=(t,R)
        if key not in res_id:
            res_id[key]=len(states); states.append(key)
        return res_id[key]
    delta={}
    init=sid(0,frozenset(fam))
    stack=[init]; seen={init}
    while stack:
        q=stack.pop(); t,R=states[q]
        if t==m: continue
        for c in '01*':
            R2=frozenset(s[1:] for s in R if s[0]==c)
            if R2:
                q2=sid(t+1,R2); delta[(q,c)]=q2
                if q2 not in seen: seen.add(q2); stack.append(q2)
    final={q for q,(t,R) in enumerate(states) if t==m and () in R}
    level={q:states[q][0] for q in range(len(states))}
    return init, delta, final, level, len(states)

def trie_dfa(fam,m):
    ids={():0}; delta={}
    for p in fam:
        for t in range(m):
            a=p[:t]; b=p[:t+1]
            if b not in ids: ids[b]=len(ids)
            delta[(ids[a],p[t])]=ids[b]
    final={ids[p] for p in fam}
    level={v:len(k) for k,v in ids.items()}
    return 0,delta,final,level,len(ids)

def build_FN(m, nprime, dfa, merged=False):
    init,delta,final,level,nq=dfa
    E=defaultdict(set)  # (v,y)->set
    def add(u,y,v): E[(u,y)].add(v)
    col={}
    V0=set()
    if not merged:
        for t in range(m):
            for c in '01*': add(('clk',t),c,('clk',t+1))
        add(('clk',m),'#',('lam',0))
        for t in range(m+1): add(('clk',t),'K','o1')
        V0={('clk',0),('z',init)}
        for (q,c),q2 in delta.items():
            add(('z',q),c,('z',q2))
            if c in '01': add(('z',q),c,('tok',q2,level[q2],c))
    else:
        # merged clock/dfa vertex c_{t,q}; complete DFA with dead states per level
        for (q,c),q2 in list(delta.items()): pass
        dead={t:('dead',t) for t in range(m+1)}
        def d2(q,c):
            if isinstance(q,tuple): return dead[q[1]+1]
            return delta.get((q,c), dead[level[q]+1])
        def lev(q): return q[1] if isinstance(q,tuple) else level[q]
        allq=set(range(nq))|set(dead.values())
        for q in allq:
            t=lev(q)
            add(('c',q),'K','o1')
            if t==m: add(('c',q),'#',('lam',0)); continue
            for c in '01*':
                q2=d2(q,c); add(('c',q),c,('c',q2))
                if c in '01' and not isinstance(q2,tuple):
                    add(('c',q),c,('tok',q2,level[q2],c))
        V0={('c',init)}
    for (q,c),q2 in delta.items():
        for i in range(1,level[q]+1):
            for a in '01': add(('tok',q,i,a),c,('tok',q2,i,a))
    for q in final:
        for i in range(1,m+1):
            for a in '01': add(('tok',q,i,a),'#',('lit',0,i,a))
    for e in range(nprime+1):
        for i in range(1,m+1):
            for b in '01':
                if e<nprime:
                    for c in '01': add(('lit',e,i,b),c,('lit',e+1,i,b))
                add(('lit',e,i,b),'q%d'%i,'o'+b)
        if e<nprime:
            for c in '01':
                add(('lam',e),c,('lam',e+1)); add(('lam',e),c,('reg',e+1,e+1,c))
        add(('lam',e),'K','o0')
        for e2 in range(nprime+1):
            add(('lam',e),'k%d'%e2,'o1' if e2==e else 'o0')
        for j in range(1,e+1):
            for c in '01':
                if e<nprime:
                    for c2 in '01': add(('reg',e,j,c),c2,('reg',e+1,j,c))
                add(('reg',e,j,c),'r%d'%j,'o'+c)
    return V0,E

def explore(V0,E):
    """enumerate all words with nonempty reached set, with run-count vectors (acyclic)."""
    out=defaultdict(dict)
    for (u,y),vs in E.items(): out[u][y]=vs
    res=[]  # (word, countdict)
    stack=[((), {v:1 for v in V0})]
    while stack:
        w,cnt=stack.pop()
        res.append((w,cnt))
        ys=set()
        for v in cnt: ys|=set(out[v].keys())
        for y in ys:
            c2=defaultdict(int)
            for v,k in cnt.items():
                for t in out[v].get(y,()):
                    c2[t]+=k
            if c2: stack.append((w+(y,),dict(c2)))
    return res, out

def check_LI(res,out):
    for w,cnt in res:
        seen={}
        for v in cnt:
            for y,ts in out[v].items():
                for t in ts:
                    if (y,t) in seen and seen[(y,t)]!=v: return (w,y,t,seen[(y,t)],v)
                    seen[(y,t)]=v
    return None
