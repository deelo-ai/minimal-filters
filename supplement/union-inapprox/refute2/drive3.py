import sys, random, itertools, time
from r2 import *

def build_Fg(P, k, g, c, T):
    """explicit simulator of Lemma 5.5; returns (delta, colour, init) as a DFA on string-keyed states."""
    l, L, Ns = P; r = len(Ns); lam = (k-1).bit_length()
    def step(state, a):
        kind = state[0]
        if kind == 'R':
            gam, p = state[1], state[2]
            n = len(gam)*l + len(p)
            if a in BITS:
                if n < k*l:
                    p2 = p + a
                    if len(p2) == l:
                        return ('R', gam + (g[p2],), '')
                    return ('R', gam, p2)
                return ('O', gam[:k-1])
            return ('P', tuple(list(gam) + [0]*(k-len(gam))), '')
        if kind == 'O':
            if a in BITS: return state
            return ('P', tuple(list(state[1]) + [0]*(k-len(state[1]))), '')
        if kind == 'P':
            if a == '#': return None
            y = state[2] + a
            if len(y) < lam + L: return ('P', state[1], y)
            j = int(y[:lam], 2) if lam else 0
            x = y[lam:]
            if j >= k: return ('hh', 0)
            return ('hh', T[(state[1][j], x)])
        return None
    def colour(state):
        return ('a', state[1]) if state[0] == 'hh' else 'e'
    return step, colour, ('R', (), '')

def check_sim(G, step, colour, init):
    st, cols, tr = det(G)
    seen = {(0, init)}; work = [(0, init)]; fs = set([init])
    while work:
        v, q = work.pop()
        if colour(q) not in cols[v]:
            return False, ('colour', v, q), len(fs)
        for a in G['Y']:
            if (v, a) in tr:
                q2 = step(q, a)
                if q2 is None:
                    return False, ('undef', v, q, a), len(fs)
                e = (tr[(v, a)], q2)
                fs.add(q2)
                if e not in seen:
                    seen.add(e); work.append(e)
    return True, None, len(fs)

def one(rnd, l, L, r, k, mode, doexact, stats):
    P = random_box(l, L, r, rnd, mode)
    U, X, A = table(P)
    tau, g = tau_sat(U, X, A, r)
    T = {}
    classes = {}
    for u in U: classes.setdefault(g[u], []).append(u)
    for ci, S in classes.items():
        for x in X:
            T[(ci, x)] = min(set.intersection(*[set(A[(u, x)]) for u in S]))
    G = build_G(P, k)
    # (dagger) on well-shaped strings, and lemma 5.3(c) on random malformed w
    Uk, Xk, Ak = power_table(U, X, A, k, r)
    for u in Uk:
        for y in Xk:
            R = reach(G, u + '#' + y)
            if R != {('h', K) for K in Ak[(u, y)]}:
                return 'FAIL dagger', P
    lam = G['lam']
    for _ in range(60):
        w = ''.join(rnd.choice(BITS) for _ in range(rnd.randint(0, k*l + 3)))
        j = rnd.randrange(2**lam) if lam else 0
        x = rnd.choice(X)
        y = (format(j, 'b').zfill(lam) if lam else '') + x
        R = reach(G, w + '#' + y)
        if j >= k: exp = set(range(r))
        else:
            active = len(w) == (j+1)*l or (j < k-1 and len(w) > (j+1)*l)
            exp = set(A[(w[j*l:(j+1)*l], x)]) if active else set()
        if R != {('h', K) for K in exp}:
            return 'FAIL 5.3c', (P, w, y)
    step, colour, init = build_Fg(P, k, g, tau, T)
    ok, why, nfs = check_sim(G, step, colour, init)
    yb = Yb(l, L, k, r, tau)
    if not ok: return 'FAIL sim %s' % (why,), P
    if nfs > yb: return 'FAIL Yb %d>%d' % (nfs, yb), P
    stats['simok'] += 1
    if doexact:
        tk = None
        if len(Uk) <= 64:
            res = tau_sat(Uk, Xk, Ak, r, hi=len(Uk))
            tk = res[0]
        m, nst, cq = exact_min(G, tk or 1, nfs)
        if m is None:
            stats['big'] += 1
        else:
            stats['exact'] += 1
            if tk is not None and m < tk:
                return 'FAIL lower m=%s < tau_k=%d' % (m, tk), P
            if m > nfs: return 'FAIL upper', P
            stats['rows'].append((l, L, r, k, mode, tau, tk, m, nfs, yb, nst, cq))
    return 'ok', None

if __name__ == '__main__':
    seed, n, kmax, doexact = int(sys.argv[1]), int(sys.argv[2]), int(sys.argv[3]), sys.argv[4] == 'exact'
    rnd = random.Random(seed)
    stats = {'simok': 0, 'exact': 0, 'big': 0, 'rows': []}
    t0 = time.time()
    for it in range(n):
        l = rnd.choice([1, 2, 3]); L = rnd.choice([1, 2, 3]); r = rnd.choice([2, 3, 4])
        k = rnd.randint(1, kmax); k = min(k, max(1, 12 // l)) if l*k>12 else k; mode = rnd.choice(['rand', 'table', 'mix'])
        res, info = one(rnd, l, L, r, k, mode, doexact, stats)
        if res != 'ok':
            print(it, res, l, L, r, k, mode); sys.exit(1)
    for row in stats['rows']:
        print('l,L,r,k,mode,tau,tau_k,m,|Fg|,Yb,#info,clique =', row)
    print('ALL OK', {k: v for k, v in stats.items() if k != 'rows'}, '%.1fs' % (time.time()-t0))
