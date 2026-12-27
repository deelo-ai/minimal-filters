"""Independent minimiser (own code, no reuse of supplement/certified-solver or sensing.py).
Filter: rooms 0..n-1, doors list of (a,b) (a==b allowed = loop), silent doors optional.
Beliefs: unknown start; belief = frozenset of rooms; silent doors give epsilon-closure.
Task 'U': output any room in belief.  Task 'L': output room if |B|=1 else '?' (exact).
min DFA via SAT with reach-overapprox encoding; increase k until SAT."""
import itertools
from pysat.solvers import Cadical153
from pysat.card import CardEnc

def closure(S, silent, n):
    adj = {v: set() for v in range(n)}
    for a, b in silent: adj[a].add(b); adj[b].add(a)
    S = set(S); st = list(S)
    while st:
        x = st.pop()
        for y in adj[x]:
            if y not in S: S.add(y); st.append(y)
    return frozenset(S)

def beliefs(n, doors, silent=()):
    B0 = closure(range(n), silent, n)
    post = {}
    seen = {B0}; st = [B0]; order = [B0]
    while st:
        B = st.pop()
        for i, (a, b) in enumerate(doors):
            N = set()
            for x in B:
                if x == a: N.add(b)
                if x == b: N.add(a)
            if not N: continue
            N = closure(N, silent, n)
            post[(B, i)] = N
            if N not in seen: seen.add(N); st.append(N); order.append(N)
    return B0, order, post

def solve_k(n, doors, k, task, silent=(), pin=True):
    B0, Bs, post = beliefs(n, doors, silent)
    outs = list(range(n)) + (['?'] if task == 'L' else [])
    if sum(1 for B in Bs if len(B) == 1) > k: return False, len(Bs)  # pigeonhole: distinct required outputs
    cnt = [0]
    def nv(): cnt[0] += 1; return cnt[0]
    R = {(B, q): nv() for B in Bs for q in range(k)}
    T = {(q, i, p): nv() for q in range(k) for i in range(len(doors)) for p in range(k)}
    O = {(q, o): nv() for q in range(k) for o in outs}
    cl = []
    def exactly_one(lits):
        cl.append(list(lits))
        for x, y in itertools.combinations(lits, 2): cl.append([-x, -y])
    for q in range(k):
        for i in range(len(doors)): exactly_one([T[q, i, p] for p in range(k)])
        exactly_one([O[q, o] for o in outs])
    if pin and sum(1 for B in Bs if len(B)==1) <= k and len(B0) > 1:
        cl.append([R[B0, q] for q in range(k)])
    else:
        cl.append([R[B0, 0]]); pin = False
    if pin:
        sing = [B for B in Bs if len(B) == 1]
        for j, B in enumerate(sorted(sing, key=lambda B: next(iter(B)))):
            if j < k: cl.append([R[B, j]])
    for (B, i), N in post.items():
        for q in range(k):
            for p in range(k):
                cl.append([-R[B, q], -T[q, i, p], R[N, p]])
    for B in Bs:
        if task == 'U': allowed = set(B)
        else: allowed = {next(iter(B))} if len(B) == 1 else {'?'}
        for q in range(k):
            for o in outs:
                if o not in allowed: cl.append([-R[B, q], -O[q, o]])
    # symmetry breaking: none (keep simple/independent)
    s = Cadical153(bootstrap_with=cl)
    r = s.solve(); s.delete()
    return r, len(Bs)

def minimum(n, doors, task, silent=(), lo=1, hi=None):
    k = lo
    while True:
        r, reach = solve_k(n, doors, k, task, silent)
        if r: return k, reach
        k += 1
        if hi and k > hi: return None, reach
