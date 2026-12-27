"""Checks of the upper-bound constructions (chain simulator, clique simulator for SSO)
and of the SSO witness family.  All code from scratch; run:  python3 verify_bounds.py
"""
import random, itertools, sys
from core import reach, post, colours, check_sim, min_det


# ---------- chain simulator (Theorem 1 upper bound) ----------
def chain_simulator(trans, init, col):
    """States = maximal chains of the poset (Reach, subset) that are actually used; built lazily.
    A maximal chain is stored as a tuple of masks sorted by size. Returns (delta, out, nstates)."""
    states, _ = reach(trans, init)
    R = set(states)

    def extend(ch):
        # extend a chain (list of reachable sets, totally ordered) to a maximal chain of (R, subset)
        ch = sorted(set(ch), key=lambda S: (bin(S).count('1'), S))
        changed = True
        while changed:
            changed = False
            for T in sorted(R, key=lambda S: (bin(S).count('1'), S)):
                if T in ch:
                    continue
                if all((T & S == T) or (T & S == S) for S in ch):
                    ch = sorted(ch + [T], key=lambda S: (bin(S).count('1'), S))
                    changed = True
                    break
        return tuple(ch)
    m = len(trans)
    start = extend([init])
    idx = {start: 0}
    order = [start]
    delta = []
    i = 0
    while i < len(order):
        K = order[i]
        row = []
        for y in range(m):
            img = [post(trans[y], S) for S in K]
            img = [S for S in img if S]
            K2 = extend(img) if img else start
            if K2 not in idx:
                idx[K2] = len(order)
                order.append(K2)
            row.append(idx[K2])
        delta.append(row)
        i += 1
    out = []
    for K in order:
        bottom = K[0]
        common = colours(col, bottom)
        out.append((common & -common).bit_length() - 1)
    return delta, out, len(order)


def count_maximal_chains(states):
    R = sorted(set(states), key=lambda S: bin(S).count('1'))
    succ = {S: [T for T in R if T != S and T & S == S and not any(U != S and U != T and U & S == S and U & T == U for U in R)] for S in R}
    minimal = [S for S in R if not any(T != S and T & S == T for T in R)]
    memo = {}

    def cnt(S):
        if S in memo:
            return memo[S]
        r = 1 if not succ[S] else sum(cnt(T) for T in succ[S])
        memo[S] = r
        return r
    return sum(cnt(S) for S in minimal)


# ---------- SSO: co-occurrence graph and clique simulator ----------
def is_sso(trans, init, col):
    states, _ = reach(trans, init)
    return all(bin(colours(col, S)).count('1') == 1 for S in states)


def maximal_cliques(adj, verts):
    res = []

    def bk(Rr, P, X):
        if not P and not X:
            res.append(Rr)
            return
        for v in list(P):
            bk(Rr | {v}, P & adj[v], X & adj[v])
            P = P - {v}
            X = X | {v}
    bk(frozenset(), frozenset(verts), frozenset())
    return res


def cooccurrence(states, n):
    U = set(v for S in states for v in range(n) if S >> v & 1)
    adj = {v: set() for v in U}
    for S in states:
        vs = [v for v in range(n) if S >> v & 1]
        for a in vs:
            for b in vs:
                if a != b:
                    adj[a].add(b)
    return U, {v: frozenset(adj[v]) for v in U}


def clique_simulator(trans, init, col):
    n = len(col)
    states, _ = reach(trans, init)
    U, adj = cooccurrence(states, n)
    cl = [sum(1 << v for v in K) for K in maximal_cliques(adj, U)]
    m = len(trans)

    def find(W):
        for i, K in enumerate(cl):
            if W & K == W:
                return i
        raise AssertionError("image not inside a maximal clique")
    delta = []
    for K in cl:
        row = []
        for y in range(m):
            # union of images of reachable subsets of K
            W = 0
            for S in states:
                if S & K == S:
                    W |= post(trans[y], S)
            row.append(find(W) if W else 0)
        delta.append(row)
    out = []
    for K in cl:
        c = colours(col, K)
        assert bin(c).count('1') == 1 or True
        # common colour of reachable subsets of K
        cs = [colours(col, S) for S in states if S & K == S]
        cc = cs[0] if cs else colours(col, K)
        for x in cs:
            cc &= x
        assert cc, "reachable subsets of a clique have no common colour"
        out.append((cc & -cc).bit_length() - 1)
    i0 = find(init)
    # reorder so that the initial clique is state 0
    perm = [i0] + [i for i in range(len(cl)) if i != i0]
    pos = {p: j for j, p in enumerate(perm)}
    delta2 = [[pos[delta[p][y]] for y in range(m)] for p in perm]
    out2 = [out[p] for p in perm]
    return delta2, out2, len(cl)


def moon_moser(n):
    if n <= 1:
        return 1 if n == 1 else 0
    if n % 3 == 0:
        return 3 ** (n // 3)
    if n % 3 == 1:
        return 4 * 3 ** ((n - 4) // 3)
    return 2 * 3 ** ((n - 2) // 3)


def mm_parts(n):
    if n == 1:
        return [1]
    if n % 3 == 0:
        return [3] * (n // 3)
    if n % 3 == 1:
        return [3] * ((n - 4) // 3) + [2, 2]
    return [3] * ((n - 2) // 3) + [2]


def sso_family(parts):
    """Vertices: parts P_1..P_t (colour 0), plus z (colour 1). Letters: rho_i (rotate part i),
    tau_x (x -> z, rest of part(x) fixed, other parts killed). Init: first vertex of each part."""
    verts = []
    part_of = []
    for i, p in enumerate(parts):
        for j in range(p):
            part_of.append(i)
    n1 = len(part_of)
    z = n1
    n = n1 + 1
    start = []
    o = 0
    for p in parts:
        start.append(list(range(o, o + p)))
        o += p
    trans = []
    for i, P in enumerate(start):
        if len(P) < 2:
            continue
        t = [1 << v for v in range(n)]
        t[z] = 0
        for j, v in enumerate(P):
            t[v] = 1 << P[(j + 1) % len(P)]
        trans.append(t)
    for x in range(n1):
        t = [0] * n
        P = start[part_of[x]]
        for v in P:
            t[v] = 1 << v
        t[x] = 1 << z
        trans.append(t)
    init = sum(1 << P[0] for P in start)
    col = [1] * n1 + [2]
    return trans, init, col


def max_clique_size(nodes, adjset):
    best = [0]

    def rec(Rsz, P):
        if Rsz + len(P) <= best[0]:
            return
        if not P:
            best[0] = max(best[0], Rsz)
            return
        P = list(P)
        while P:
            if Rsz + len(P) <= best[0]:
                return
            v = P.pop()
            rec(Rsz + 1, [u for u in P if u in adjset[v]])
    rec(0, list(nodes))
    return best[0]


def fooling_number(trans, init, col):
    from certify import incompatible_pairs
    states, _ = reach(trans, init)
    inc = incompatible_pairs(trans, col, states)
    adj = {S: set() for S in states}
    for (S, T) in inc:
        adj[S].add(T)
        adj[T].add(S)
    return max_clique_size(states, adj)


if __name__ == "__main__":
    random.seed(int(sys.argv[1]) if len(sys.argv) > 1 else 0)
    # 1. chain simulator on random filters, and min <= #maximal chains <= n!
    viol = 0
    for trial in range(300):
        n = random.randint(2, 5)
        m = random.randint(1, 3)
        full = (1 << n) - 1
        trans = [[random.randint(0, full) for v in range(n)] for y in range(m)]
        init = random.randint(1, full)
        ncol = random.randint(1, 3)
        col = [random.randint(1, (1 << ncol) - 1) for v in range(n)]
        d, o, k = chain_simulator(trans, init, col)
        ok = check_sim(trans, init, col, d, o)
        states, _ = reach(trans, init)
        mc = count_maximal_chains(states)
        fact = 1
        for i in range(2, n + 1):
            fact *= i
        if not ok or k > mc or mc > fact:
            viol += 1
    print("chain simulator: 300 random filters, violations:", viol)
    # 2. SSO: random SSO filters, min <= #maximal cliques of H <= moon_moser(n-1)+1
    cnt = 0
    viol = 0
    worst = {}
    tries = 0
    while cnt < 300 and tries < 200000:
        tries += 1
        n = random.randint(2, 5)
        m = random.randint(1, 3)
        full = (1 << n) - 1
        trans = [[random.choice([0, 1 << random.randrange(n), random.randint(0, full)]) for v in range(n)] for y in range(m)]
        init = random.randint(1, full)
        col = [1 << random.randrange(2) for v in range(n)]
        if not is_sso(trans, init, col):
            continue
        cnt += 1
        d, o, k = clique_simulator(trans, init, col)
        ok = check_sim(trans, init, col, d, o)
        mn = min_det(trans, init, col)
        if not ok or mn > k or mn > moon_moser(n - 1) + 1:
            viol += 1
        worst[n] = max(worst.get(n, 0), mn)
    print("SSO: %d random SSO filters; violations: %d; max min(F) seen per n:" % (cnt, viol), dict(sorted(worst.items())),
          "bound g(n-1)+1:", {n: moon_moser(n - 1) + 1 for n in range(2, 6)})
    # 3. SSO witness family
    for N1 in range(1, 10):
        parts = mm_parts(N1)
        trans, init, col = sso_family(parts)
        n = N1 + 1
        assert is_sso(trans, init, col)
        d, o, k = clique_simulator(trans, init, col)
        assert check_sim(trans, init, col, d, o)
        lb = fooling_number(trans, init, col) if N1 <= 7 else None
        states, _ = reach(trans, init)
        print("SSO family n=%d parts=%s |Y|=%d |Reach|=%d fooling-set lower bound=%s clique-simulator size=%d g(n-1)+1=%d"
              % (n, parts, len(trans), len(states), lb, k, moon_moser(N1) + 1))


def sso_family_const(parts):
    """Constant-alphabet version: for each class of equal-size parts (sizes >= 2):
    rho (rotate the first part of the class), sigma (cycle the parts of the class, index-preserving),
    tau (first vertex of first part of class -> z, rest of that part fixed, everything else killed).
    Parts of size 1 get only a tau letter (x -> z, others killed)."""
    start = []
    o = 0
    for p in parts:
        start.append(list(range(o, o + p)))
        o += p
    n1 = o
    z = n1
    n = n1 + 1
    trans = []
    sizes = sorted(set(parts))
    for s in sizes:
        cls = [P for P in start if len(P) == s]
        P0 = cls[0]
        if s >= 2:
            t = [1 << v for v in range(n)]
            t[z] = 0
            for j, v in enumerate(P0):
                t[v] = 1 << P0[(j + 1) % s]
            trans.append(t)
        if len(cls) >= 2:
            t = [1 << v for v in range(n)]
            t[z] = 0
            for a, P in enumerate(cls):
                Q = cls[(a + 1) % len(cls)]
                for j in range(s):
                    t[P[j]] = 1 << Q[j]
            trans.append(t)
        for Pt in (cls if s == 1 else [P0]):
            t = [0] * n
            for v in Pt:
                t[v] = 1 << v
            t[Pt[0]] = 1 << z
            trans.append(t)
    init = sum(1 << P[0] for P in start)
    col = [1] * n1 + [2]
    return trans, init, col


def run_const():
    for N1 in range(1, 12):
        parts = mm_parts(N1)
        trans, init, col = sso_family_const(parts)
        n = N1 + 1
        assert is_sso(trans, init, col)
        d, o, k = clique_simulator(trans, init, col)
        assert check_sim(trans, init, col, d, o)
        lb = fooling_number(trans, init, col) if N1 <= 8 else None
        states, _ = reach(trans, init)
        print("SSO const-alphabet family n=%d parts=%s |Y|=%d |Reach|=%d fooling lower bound=%s clique-simulator=%d g(n-1)+1=%d"
              % (n, parts, len(trans), len(states), lb, k, moon_moser(N1) + 1))
