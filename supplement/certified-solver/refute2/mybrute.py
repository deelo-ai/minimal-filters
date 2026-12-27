"""Independent exact PFDM minimiser (refuter #2). No code from lazymin/minimize.
Filter given as: n, A, succ[v][a] = frozenset, col[v] = frozenset of ints, V0 frozenset."""
import random, sys
sys.setrecursionlimit(100000)

def determinise(n, A, succ, col, V0):
    V0 = frozenset(V0)
    ids = {V0: 0}; sets = [V0]; d = []
    i = 0
    while i < len(sets):
        S = sets[i]; row = []
        for a in range(A):
            T = frozenset(w for v in S for w in succ[v][a])
            if not T: row.append(-1); continue
            if T not in ids: ids[T] = len(sets); sets.append(T)
            row.append(ids[T])
        d.append(row); i += 1
    cm = [frozenset().union(*[col[v] for v in S]) for S in sets]
    return sets, d, cm

LIMIT=[300000]
def exists_k(d, cm, A, k, NC, nodes=None):
    nodes = [0]
    """Is there a complete k-state DFA (q0=0) with out(q) in C(S) for all reachable (S,q)?"""
    full = frozenset(range(NC))
    # state: trans dict, masks list, pairs set
    def rec(trans, masks, pairs, stack, used):
        nodes[0] += 1
        if nodes[0] > LIMIT[0]: raise TimeoutError
        while stack:
            S, q = stack.pop()
            for a in range(A):
                t = d[S][a]
                if t < 0: continue
                if (q, a) in trans:
                    q2 = trans[(q, a)]
                    if (t, q2) not in pairs:
                        m = masks[q2] & cm[t]
                        if not m: return False
                        masks[q2] = m; pairs.add((t, q2)); stack.append((t, q2))
                else:
                    # branch
                    stack.append((S, q))
                    for q2 in range(min(used + 1, k)):
                        tr2 = dict(trans); tr2[(q, a)] = q2
                        ms = list(masks); ps = set(pairs); st = list(stack)
                        u2 = max(used, q2 + 1)
                        if (t, q2) not in ps:
                            m = ms[q2] & cm[t]
                            if not m: continue
                            ms[q2] = m; ps.add((t, q2)); st.append((t, q2))
                        if rec(tr2, ms, ps, st, u2): return True
                    return False
        return True
    masks = [full] * k
    m = cm[0]
    if not m: return False
    masks[0] = m
    return rec({}, masks, {(0, 0)}, [(0, 0)], 1)

def exact_min(n, A, succ, col, V0, NC, kmax=12):
    sets, d, cm = determinise(n, A, succ, col, V0)
    if len(sets) > 60: return None, len(sets)
    for k in range(1, kmax + 1):
        try:
            if exists_k(d, cm, A, k, NC): return k, len(sets)
        except TimeoutError:
            return None, len(sets)
    return None, len(sets)

def rand_filter(rng):
    n = rng.randint(1, 9)
    A = rng.choice([1, 2, 2, 3])
    NC = rng.choice([2, 3, 4])
    pe = rng.choice([0.2, 0.4, 0.6, 0.9]); pb = rng.choice([0.0, 0.2, 0.5])
    succ = []
    for v in range(n):
        row = []
        for a in range(A):
            s = set()
            if rng.random() < pe:
                s.add(rng.randrange(n))
                while rng.random() < pb: s.add(rng.randrange(n))
            row.append(frozenset(s))
        succ.append(row)
    col = []
    for v in range(n):
        c = {rng.randrange(NC)}
        while rng.random() < rng.choice([0.0, 0.3, 0.6]): c.add(rng.randrange(NC))
        col.append(frozenset(c))
    V0 = frozenset(rng.sample(range(n), rng.randint(1, min(n, 3))))
    return n, A, succ, col, V0, NC
