"""Test Theorem G (group worlds): for a union of permutation automata (every letter a total
permutation of the regions), min(F) = min{[G:K] : K <= G, every right coset Kg has a colour
admissible at V0.(h g) for all h in K}.
Usage: python3 group_test.py SEED N [nmax] [mode]
  mode 'dir': letters z and zbar = z^{-1} (directional beams), 'und': involutions (undirected beams)
"""
import sys, random, itertools
from pfdm import sat_min, colours_of, info_automaton, check_simulator

def compose(a, b):  # apply a then b
    return tuple(b[x] for x in a)

def inverse(a):
    r = [0]*len(a)
    for i, x in enumerate(a):
        r[x] = i
    return tuple(r)

def closure(gens, n):
    e = tuple(range(n))
    G = {e}
    frontier = [e]
    while frontier:
        nf = []
        for g in frontier:
            for s in gens:
                h = compose(g, s)
                if h not in G:
                    G.add(h); nf.append(h)
        frontier = nf
    return frozenset(G)

def all_subgroups(G, n):
    subs = set()
    cyc = set()
    for g in G:
        cyc.add(closure([g], n))
    subs |= cyc
    frontier = list(subs)
    while frontier:
        nf = []
        for H in frontier:
            for C in cyc:
                if not C <= H:
                    J = closure(list(H) + list(C), n) if len(H) < 50 else closure(gens_of(H) + gens_of(C), n)
                    if J not in subs:
                        subs.add(J); nf.append(J)
        frontier = nf
    return subs

def gens_of(H):
    # small generating set by greedy
    H = list(H)
    n = len(H[0])
    gens = []
    cur = closure([], n)
    for h in H:
        if h not in cur:
            gens.append(h)
            cur = closure(gens, n)
    return gens

def coherent_min(G, n, V0, col):
    V0 = frozenset(V0)
    img = {}
    for g in G:
        img[g] = colours_of(frozenset(g[v] for v in V0), col)
    best = None; bestK = None
    subs = all_subgroups(G, n)
    for K in sorted(subs, key=lambda H: -len(H)):
        idx = len(G) // len(K)
        if best is not None and idx >= best:
            continue
        ok = True
        seen = set()
        for g in G:
            if g in seen:
                continue
            coset = [compose(h, g) for h in K]
            seen.update(coset)
            common = None
            for x in coset:
                common = img[x] if common is None else (common & img[x])
                if not common:
                    break
            if not common:
                ok = False; break
        if ok:
            best = idx; bestK = K
    return best, len(subs), bestK

def random_world(rng, nmax, mode):
    n = rng.randint(2, nmax)
    nl = rng.randint(1, 2) if mode == 'dir' else rng.randint(1, 3)
    letters = []
    delta = {}
    perms = []
    for l in range(nl):
        if mode == 'dir':
            p = list(range(n)); rng.shuffle(p); p = tuple(p)
            delta['a%d' % l] = {v: p[v] for v in range(n)}
            pi = inverse(p)
            delta['A%d' % l] = {v: pi[v] for v in range(n)}
            letters += ['a%d' % l, 'A%d' % l]
            perms.append(p)
        else:
            # random involution
            vs = list(range(n)); rng.shuffle(vs)
            p = list(range(n))
            i = 0
            while i + 1 < len(vs):
                if rng.random() < 0.7:
                    p[vs[i]], p[vs[i+1]] = vs[i+1], vs[i]
                    i += 2
                else:
                    i += 1
            p = tuple(p)
            delta['u%d' % l] = {v: p[v] for v in range(n)}
            letters.append('u%d' % l)
            perms.append(p)
    ncol = rng.randint(2, 4)
    col = [frozenset(rng.sample(range(ncol), rng.choice([1, 1, 1, 1, 2]))) for _ in range(n)]
    V0 = rng.sample(range(n), rng.choice([1, 1, 1, 2, 2, 3]) if n > 2 else 1)
    return n, letters, delta, perms, col, V0

def main():
    seed = int(sys.argv[1]); N = int(sys.argv[2])
    nmax = int(sys.argv[3]) if len(sys.argv) > 3 else 5
    mode = sys.argv[4] if len(sys.argv) > 4 else 'dir'
    rng = random.Random(seed)
    mism = 0; hist = {}
    maxG = 0
    for it in range(N):
        n, letters, delta, perms, col, V0 = random_world(rng, nmax, mode)
        G = closure(perms, n)
        maxG = max(maxG, len(G))
        cm, ns, K = coherent_min(G, n, V0, col)
        # explicit coset automaton for K, checked exactly
        cos = {}
        reps = []
        for g in sorted(G):
            if g in cos: continue
            c = frozenset(compose(h, g) for h in K)
            for x in c: cos[x] = len(reps)
            reps.append(g)
        img = lambda g: colours_of(frozenset(g[v] for v in V0), col)
        Dt = []; Do = []
        for r in reps:
            Dt.append({z: cos[compose(r, tuple(delta[z][v] for v in range(n)))] for z in letters})
            common = None
            for h in K:
                x = img(compose(h, r)); common = x if common is None else common & x
            Do.append(sorted(common, key=str)[0])
        okc = check_simulator(Dt, Do, cos[tuple(range(n))], V0, delta, letters, col)[0]
        if not okc:
            mism += 1; print('COSET AUTOMATON FAILS', it)
        sm, sol, ninfo = sat_min(V0, delta, letters, col, kmax=len(G) + 1)
        # also build the coset automaton explicitly and check it exactly
        hist[sm] = hist.get(sm, 0) + 1
        if cm != sm:
            mism += 1
            print('MISMATCH', it, n, perms, col, V0, cm, sm)
        if it % 25 == 0: print('progress', it, 'min', sm, '|G|', len(G), 'subgroups', ns, flush=True)
    print('mode', mode, 'checked', N, 'mismatches', mism, 'histogram of minima', dict(sorted(hist.items())), 'max |G|', maxG)

if __name__ == '__main__':
    main()
