# Independent check (refuter 3): builds the language L and required outputs S(s) of Section 3.1
# directly from the table (no filter), decides "exists K-state DFA output-simulating" by my own SAT
# encoding (string-tree node -> state map), and compares with brute-force tileability.
import itertools, random, sys
from pysat.solvers import Cadical153
from pysat.card import CardEnc

def build_spec(b, beta, T, Rh, Rv, t0):
    B = 2*beta; Sig = list(itertools.product((0,1), repeat=b)); n = b*beta
    C = frozenset(['I','TILE','BAD','B0','B1'])
    S = {}
    def bits(w): return [x for blk in w for x in blk]
    def val(blks):
        v = 0
        for blk in blks:
            for x in blk: v = 2*v + x
        return v
    words = [()]
    for d in range(1, B+1): words += [tuple(w) for w in itertools.product(Sig, repeat=d)]
    for w in words:
        S[('blk',)+w] = frozenset(['I'])
        bw = bits(w)
        for i in range(1, 2*n+1):
            S[('blk',)+w+(('?',i),)] = frozenset(['B%d' % bw[i-1]]) if i <= b*len(w) else frozenset(['BAD'])
    S[(('#',),)] = frozenset(['BAD'])
    for c in T:
        S[(('pi',c),)] = frozenset(['TILE'])
        for d in T:
            S[(('pi',c),('t',d))] = frozenset(['I']) if d == c else frozenset(['BAD'])
        S[(('pi',c),('t',c),('?',1))] = frozenset(['BAD'])
    S[(('h',),)] = frozenset(['I']); S[(('v',),)] = frozenset(['I'])
    S[()] = frozenset(['I'])
    addrs = [tuple(w) for w in itertools.product(Sig, repeat=B)]
    for u in addrs:
        U = tuple(('s',x) for x in u)
        S[U+(('#',),)] = frozenset(['TILE'])
        for a in T:
            base = U+(('#',),('t',a))
            S[base] = frozenset(['BAD']) if (all(sum(x)==0 for x in u) and a != t0) else C
            for d in range(1, B+1):
                for w in itertools.product(Sig, repeat=d):
                    S[base+tuple(('s',x) for x in w)] = C
            for u2 in addrs:
                U2 = tuple(('s',x) for x in u2)
                S[base+U2+(('#',),)] = C
                for a2 in T:
                    cl = base+U2+(('#',),('t',a2))
                    S[cl] = C
                    hadj = val(u2[beta:]) == val(u[beta:]) and val(u2[:beta]) == val(u[:beta])+1
                    vadj = val(u2[:beta]) == val(u[:beta]) and val(u2[beta:]) == val(u[beta:])+1
                    S[cl+(('h',),)] = frozenset(['BAD']) if (hadj and (a,a2) not in Rh) else C
                    S[cl+(('v',),)] = frozenset(['BAD']) if (vadj and (a,a2) not in Rv) else C
    # normalise block words to ('s',x) symbols
    S2 = {}
    for s, o in S.items():
        if s and s[0] == 'blk':
            s = tuple(('s',x) for x in s[1:] if not (isinstance(x, tuple) and x and x[0] == '?')) + tuple(x for x in s[1:] if isinstance(x, tuple) and x and x[0] == '?')
        S2[s] = o
    return S2

def fooling(b, beta, T):
    B = 2*beta; Sig = list(itertools.product((0,1), repeat=b))
    R = [()]
    for d in range(1, B+1): R += [tuple(('s',x) for x in w) for w in itertools.product(Sig, repeat=d)]
    R += [(('pi',c),) for c in T] + [(('#',),), (('s',(0,)*b),('?',1)), (('s',(1,)+(0,)*(b-1)),('?',1))]
    return R

def exists_sim(S, K, R=None):
    nodes = sorted(S, key=len); idx = {s:i for i,s in enumerate(nodes)}
    syms = sorted({s[-1] for s in nodes if s}, key=str)
    cols = ['I','TILE','BAD','B0','B1']
    top = [0]
    def nv(): top[0] += 1; return top[0]
    x = {(i,q): nv() for i in range(len(nodes)) for q in range(K)}   # node i -> state q
    d = {(q,y,p): nv() for q in range(K) for y in syms for p in range(K)}
    col = {(q,c): nv() for q in range(K) for c in cols}
    cl = []
    def exactly_one(lits):
        cl.append(lits)
        for a,bb in itertools.combinations(lits,2): cl.append([-a,-bb])
    for i in range(len(nodes)): exactly_one([x[i,q] for q in range(K)])
    for q in range(K):
        exactly_one([col[q,c] for c in cols])
        for y in syms:
            for p1,p2 in itertools.combinations(range(K),2): cl.append([-d[q,y,p1],-d[q,y,p2]])
    cl.append([x[idx[()],0]])
    for s,i in idx.items():
        for q in range(K):
            for c in cols:
                if c not in S[s]: cl.append([-x[i,q], -col[q,c]])
        if s:
            j = idx[s[:-1]]; y = s[-1]
            for q in range(K):
                for p in range(K):
                    cl.append([-x[j,q], -d[q,y,p], x[i,p]])
                    cl.append([-x[j,q], -x[i,p], d[q,y,p]])
    if R is not None:   # fooling set members pairwise distinct -> WLOG state i (with root 0)
        assert R[0] == ()
        for k, r in enumerate(R): cl.append([x[idx[r], k]])
    s = Cadical153(bootstrap_with=cl)
    return s.solve()

def tileable(n, T, t0, Rh, Rv):
    W = 2**n; g = {}
    cells = [(xx,yy) for yy in range(W) for xx in range(W)]
    def rec(i):
        if i == len(cells): return True
        xx,yy = cells[i]
        for a in ([t0] if i == 0 else T):
            if xx>0 and (g[(xx-1,yy)],a) not in Rh: continue
            if yy>0 and (g[(xx,yy-1)],a) not in Rv: continue
            g[(xx,yy)] = a
            if rec(i+1): return True
        return False
    return rec(0)

if __name__ == '__main__':
    b, beta, nT, trials, seed = map(int, sys.argv[1:6])
    random.seed(seed); stats = {}
    for tr in range(trials):
        T = list(range(nT)); t0 = 0
        p = random.choice([0.3,0.5,0.7])
        Rh = {(a,c) for a in T for c in T if random.random() < p}
        Rv = {(a,c) for a in T for c in T if random.random() < p}
        S = build_spec(b, beta, T, Rh, Rv, t0)
        R = fooling(b, beta, T); k0 = len(R)
        til = tileable(b*beta, T, t0, Rh, Rv)
        sim = exists_sim(S, k0, R)
        stats[(til, sim)] = stats.get((til, sim), 0) + 1
        print(tr, 'tileable', til, 'min<=k0', sim, '|L|', len(S), 'k0', k0, flush=True)
    print('summary (tileable, min<=k0):', stats)
