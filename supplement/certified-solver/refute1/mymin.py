"""Independent exact minimiser (refuter #1). Determinise fully (own code), then
backtracking DFA synthesis over the product: BFS over pairs (S,q); when delta(q,a)
is undefined, branch on existing states or one fresh state (canonical order);
per-state colour mask = AND of C(S) over pairs; prune on empty mask."""
import sys
sys.setrecursionlimit(100000)

def determinise(n, A, succ, col, init):
    # succ[a][v] = set of successors; col[v] = set of colours
    ids = {}; sets = []; delta = []; cm = []
    def get(S):
        if S not in ids:
            ids[S] = len(sets); sets.append(S); delta.append(None)
            c = frozenset().union(*[col[v] for v in S]) if S else frozenset()
            cm.append(c)
        return ids[S]
    get(frozenset(init))
    i = 0
    while i < len(sets):
        S = sets[i]; row = []
        for a in range(A):
            S2 = frozenset(w for v in S for w in succ[a][v])
            row.append(get(S2) if S2 else -1)
        delta[i] = row; i += 1
    return sets, delta, cm

def exists_k(D, cm, A, colours, k):
    # search: trans dict, pairs set, mask per q
    full = frozenset(colours)
    trans = {}
    mask = [full] * k
    pairs = set()
    used = [1]
    def run(work):
        # work: list of pairs to process; returns True if completion possible
        # process pairs; at first undefined transition needed, branch.
        stack = list(work)
        added = []  # for undo: (pair, oldmask_q)
        while stack:
            (i, q) = stack.pop()
            if (i, q) in pairs: continue
            m = mask[q] & cm[i]
            if not m:
                undo(added); return False
            added.append(((i, q), mask[q])); pairs.add((i, q)); mask[q] = m
            for a in range(A):
                j = D[i][a]
                if j < 0: continue
                if (q, a) in trans:
                    stack.append((j, trans[(q, a)]))
                else:
                    # need a decision; push back remaining and branch
                    pass
        # find a needed undefined transition
        need = None
        for (i, q) in pairs:
            for a in range(A):
                if D[i][a] >= 0 and (q, a) not in trans:
                    need = (q, a); break
            if need: break
        if need is None:
            return True
        q, a = need
        opts = list(range(used[0])) + ([used[0]] if used[0] < k else [])
        for t in opts:
            fresh = (t == used[0])
            if fresh: used[0] += 1
            trans[(q, a)] = t
            newwork = [(D[i][a], t) for (i, qq) in list(pairs) if qq == q and D[i][a] >= 0]
            if run(newwork):
                return True
            del trans[(q, a)]
            if fresh: used[0] -= 1
        undo(added)
        return False
    def undo(added):
        for (p, old) in reversed(added):
            pairs.discard(p); mask[p[1]] = old
    return run([(0, 0)])

def minimum(n, A, succ, col, init, colours, kmax=12):
    sets, D, cm = determinise(n, A, succ, col, init)
    for k in range(1, kmax + 1):
        if exists_k(D, cm, A, colours, k):
            return k, len(sets)
    return None, len(sets)
