"""Independent min-separating-DFA solver (refuter #2). Instance = dict word(tuple)->tests,
where tests is a dict test_id -> bool (label seen by the test letter).  For a plain sample, test id 0 = the
state's acceptance.  DFA: complete, states 0..n-1, start 0; acc[t][q] free booleans (one per test letter;
for plain samples acceptance of state itself).  Note: for D_k the test letter #_i leads to some state whose
acceptance is read; with >=2 states acc_i[q] can be chosen freely, so this is exact for n>=2."""
import itertools, sys
from pysat.solvers import Solver

def trie(inst):
    nodes = {(): 0}; order = [()]; tests = {}
    for w in inst:
        for j in range(len(w)+1):
            p = w[:j]
            if p not in nodes:
                nodes[p] = len(order); order.append(p)
    for w, ts in inst.items():
        tests[nodes[w]] = ts
    return nodes, order, tests

def conflict(ta, tb):
    for t, b in ta.items():
        if t in tb and tb[t] != b: return True
    return False

def solve(inst, n, alphabet, testids, timeout=None, solver='cadical153', bfs=True):
    nodes, order, tests = trie(inst)
    cnt = [0]
    def nv():
        cnt[0] += 1; return cnt[0]
    N = len(order)
    x = [[nv() for q in range(n)] for u in range(N)]
    t = {(q, a, r): nv() for q in range(n) for a in alphabet for r in range(n)}
    acc = {(ti, q): nv() for ti in testids for q in range(n)}
    S = Solver(name=solver)
    # greedy clique of directly-conflicting labelled nodes for symmetry breaking
    lab = [u for u in range(N) if u in tests]
    clique = []
    for u in sorted(lab, key=lambda u: -len(tests[u])):
        if all(conflict(tests[u], tests[v]) for v in clique):
            clique.append(u)
        if len(clique) >= n: break
    if len(clique) > n:
        return False, None
    if n == 1: bfs = False
    # root to state 0 unless clique used; keep it simple: clique[i] -> state i+? we fix clique only
    if not bfs:
        for i, u in enumerate(clique):
            S.add_clause([x[u][i]])
    else:
        S.add_clause([x[0][0]])
        tt = {}
        for i in range(n):
            for j in range(n):
                v = nv(); tt[i, j] = v
                S.add_clause([-v] + [t[i, a, j] for a in alphabet])
                for a in alphabet: S.add_clause([v, -t[i, a, j]])
        p = {}
        for j in range(1, n):
            for i in range(j):
                v = nv(); p[j, i] = v
                S.add_clause([-v, tt[i, j]])
                for k2 in range(i): S.add_clause([-v, -tt[k2, j]])
                S.add_clause([v, -tt[i, j]] + [tt[k2, j] for k2 in range(i)])
            S.add_clause([p[j, i] for i in range(j)])
        for j in range(1, n-1):
            for i in range(j):
                for k2 in range(i):
                    S.add_clause([-p[j, i], -p[j+1, k2]])
        al = list(alphabet)
        mm = {}
        for i in range(n):
            for j in range(n):
                for ai, a in enumerate(al):
                    v = nv(); mm[i, a, j] = v
                    S.add_clause([-v, t[i, a, j]])
                    for b in al[:ai]: S.add_clause([-v, -t[i, b, j]])
                    S.add_clause([v, -t[i, a, j]] + [t[i, b, j] for b in al[:ai]])
        for j in range(1, n-1):
            for i in range(j):
                for ai, a in enumerate(al):
                    for b in al[:ai]:
                        S.add_clause([-p[j, i], -p[j+1, i], -mm[i, a, j], -mm[i, b, j+1]])
    for u in range(N):
        S.add_clause(x[u])
        for q in range(n):
            for r in range(q+1, n):
                S.add_clause([-x[u][q], -x[u][r]])
    for q in range(n):
        for a in alphabet:
            S.add_clause([t[q, a, r] for r in range(n)])
            for r in range(n):
                for s in range(r+1, n):
                    S.add_clause([-t[q, a, r], -t[q, a, s]])
    for p in order:
        u = nodes[p]
        for a in alphabet:
            ch = p + (a,)
            if ch in nodes:
                v = nodes[ch]
                for q in range(n):
                    for r in range(n):
                        S.add_clause([-x[u][q], -t[q, a, r], x[v][r]])
        if u in tests:
            for ti, b in tests[u].items():
                for q in range(n):
                    S.add_clause([-x[u][q], acc[ti, q] if b else -acc[ti, q]])
    ok = S.solve()
    if not ok:
        return False, None
    m = set(l for l in S.get_model() if l > 0)
    # read off DFA, start = state of root
    delta = {(q, a): r for (q, a, r), v in t.items() if v in m}
    A = {(ti, q): (acc[ti, q] in m) for ti in testids for q in range(n)}
    start = [q for q in range(n) if x[0][q] in m][0]
    return True, (start, delta, A)

def check(inst, dfa):
    start, delta, A = dfa
    for w, ts in inst.items():
        q = start
        for a in w: q = delta[q, a]
        for ti, b in ts.items():
            if A[ti, q] != b: return False
    return True

def minsep(inst, alphabet, testids, lo=1, hi=None):
    n = lo
    while True:
        ok, d = solve(inst, n, alphabet, testids)
        if ok:
            assert check(inst, d)
            return n, d
        n += 1

def plain(A):
    """A: dict word->bool -> instance with test 0"""
    return {w: {0: b} for w, b in A.items()}

def freepow(A, k, sigma):
    """free disjunctive power, independent implementation: all words w over k*sigma letters with |w|<=k*L;
    test i labelled iff pi_i(w) labelled in A."""
    L = max(len(w) for w in A); M = k*L
    pref = set()
    for w in A:
        for j in range(len(w)+1): pref.add(w[:j])
    inst = {}
    # DFS over words, prune when no component is a prefix of an A word
    def rec(w, comps):
        ts = {}
        for i in range(k):
            if comps[i] in A: ts[i] = A[comps[i]]
        if ts: inst[w] = ts
        if len(w) == M: return
        for i in range(k):
            for a in range(sigma):
                c2 = list(comps); c2[i] = comps[i] + (a,)
                if any(c in pref for c in c2):
                    rec(w + (i*sigma+a,), c2)
    rec((), [()]*k)
    return inst

def perfectpow(A, k, sigma):
    """layered perfect shuffle: all A words have length L; w = round-robin of k length-L words over Sigma
    (all words over Sigma, other comps arbitrary); test i labelled iff comp i in A. Prefixes of the shuffle only."""
    L = max(len(w) for w in A)
    inst = {}
    for comps in itertools.product(itertools.product(range(sigma), repeat=L), repeat=k):
        ts = {i: A[comps[i]] for i in range(k) if comps[i] in A}
        if not ts: continue
        w = tuple(i*sigma + comps[i][r] for r in range(L) for i in range(k))
        inst[w] = ts
    return inst
