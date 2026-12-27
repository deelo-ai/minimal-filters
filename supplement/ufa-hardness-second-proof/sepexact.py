"""Round-2: exact min_sep for F_N via the cover encoding on C(ii)(F_N) (min_sep = min(G)-1), with a
PROVED clique of size |D|(T+1) pinned (D = maximum pairwise-disjoint subfamily): the strings p and p#v
(p in D, v in {0,1}^{<=n'}); pairwise conflict is re-verified by code. V(eps) is NOT pinned; instead some
member must contain V0 (selector variables)."""
import sys, time, itertools
from pysat.solvers import Cadical153
from pysat.card import CardEnc, EncType
from filt import *
from upper import trie_dfa, build_FN, cii, hit_number

def word_set(F, w):
    S = frozenset(F['V0'])
    for y in w: S = post(F, S, y)
    return S

def max_disjoint(fam):
    dis = lambda p, q: any(a != b and '*' not in (a, b) for a, b in zip(p, q))
    best = []
    def rec(i, cur):
        nonlocal best
        if len(cur) + len(fam) - i <= len(best): return
        if i == len(fam):
            best = list(cur); return
        if all(dis(fam[i], c) for c in cur): rec(i + 1, cur + [fam[i]])
        rec(i + 1, cur)
    rec(0, []); return best

def proved_clique(F, D, n1):
    vs = [''.join(t) for e in range(n1 + 1) for t in itertools.product('01', repeat=e)]
    words = [list(p) for p in D] + [list(p) + ['#'] + list(v) for p in D for v in vs]
    return [word_set(F, w) for w in words]

def cover_sat_free(F, k, pin, sets):
    Rv = sorted(set().union(*sets), key=repr); vid = {v: i for i, v in enumerate(Rv)}
    C = sorted({F['col'][v] for v in Rv}, key=repr); cid = {c: i for i, c in enumerate(C)}
    top = [0]
    def nv(): top[0] += 1; return top[0]
    x = [[nv() for i in range(k)] for v in Rv]; col = [[nv() for c in C] for i in range(k)]
    cls = []
    for i in range(k):
        cls += CardEnc.atmost([col[i][c] for c in range(len(C))], 1, top_id=top[0], encoding=EncType.pairwise).clauses
    for v in Rv:
        for i in range(k): cls.append([-x[vid[v]][i], col[i][cid[F['col'][v]]]])
    Ys = sorted({y for v in Rv for y in F['tr'].get(v, {})}, key=repr)
    for y in Ys:
        srcs = [v for v in Rv if F['tr'].get(v, {}).get(y)]
        for i in range(k):
            ev = [nv() for j in range(k)]
            for v in srcs:
                cls.append([-x[vid[v]][i]] + ev)
                for w in F['tr'][v][y]:
                    if w in vid:
                        for j in range(k): cls.append([-x[vid[v]][i], -ev[j], x[vid[w]][j]])
    sel = [nv() for i in range(k)]; cls.append(sel)
    for i in range(k):
        for v in F['V0']: cls.append([-sel[i], x[vid[v]][i]])
    if len(pin) > k: return False
    for i, S in enumerate(pin):
        for v in S: cls.append([x[vid[v]][i]])
    s = Cadical153(bootstrap_with=cls); r = s.solve(); s.delete(); return r

def exact_min_sep(fam, m, n1, D=None, kmax=None, check_clique=True):
    N = trie_dfa(fam, m); F, _ = build_FN(N, m, n1); G = cii(F, {'o1'}, {'o0'})
    rs, _ = reached(G); sets = list(rs)
    D = D if D is not None else max_disjoint(fam)
    pin = proved_clique(G, D, n1)
    if check_clique:
      isb = bad_pairs(G)
      assert all(sets_conflict(isb, pin[i], pin[j]) for i in range(len(pin)) for j in range(i + 1, len(pin))), 'clique'
    k = len(pin)
    while kmax is None or k <= kmax:
        if cover_sat_free(G, k, pin, sets): return k - 1, len(pin), len(sets)   # min_sep = min(G) - 1
        k += 1
    return None, len(pin), len(sets)

if __name__ == '__main__':
    import random
    m, n1, N, seed = map(int, sys.argv[1:5]); rng = random.Random(seed); T = 2**(n1+1) - 1; cnt = {}
    allpat = [''.join(p) for p in itertools.product('01*', repeat=m)]
    for it in range(N):
        fam = sorted(set(rng.sample(allpat, rng.randint(1, min(len(allpat), int(sys.argv[5]) if len(sys.argv) > 5 else 7)))))
        h = hit_number(fam, m); t0 = time.time()
        ms, cl, nc = exact_min_sep(fam, m, n1)
        eq = ms == h * (T + 1)
        print(f"m={m} n'={n1} T={T} fam={fam} h={h} |D|={cl//(T+1)} cells={nc} min_sep={ms} h(T+1)={h*(T+1)} equal={eq} ({time.time()-t0:.1f}s)", flush=True)
        cnt[eq] = cnt.get(eq, 0) + 1
    print('summary equal h(T+1):', cnt)
