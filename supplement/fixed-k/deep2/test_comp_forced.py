"""Compression Theorem in the genuinely compressive regime (ground set smaller than the bank).
r=1: Sperner codes, banks of up to 10 vertices on 5 bits; r=2: the 12 lines of the affine plane
AG(2,3) (3-sets of a 9-set, pairwise intersection <= 1, hence 2-cover-free), banks of up to 12
vertices on 9 bits.  Random deterministic filters obeying the appearance bound r per
(letter, colour bank).  Checks min(F) = min(F~) (SAT on both; enumeration decider on F~ for k<=2)
and that every J-free information state of F~ is the code of a reachable vertex of F.
usage: python3 test_comp_forced.py SEED TRIALS R"""
import sys, os, random, itertools
sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), '..'))
import pfdm, constructions
from enum_alg import sim_exists_enum


def ag23_lines():
    pts = [(x, y) for x in range(3) for y in range(3)]
    idx = {p: i for i, p in enumerate(pts)}
    lines = set()
    for p in pts:
        for d in [(0, 1), (1, 0), (1, 1), (1, 2)]:
            lines.add(frozenset(idx[((p[0] + t * d[0]) % 3, (p[1] + t * d[1]) % 3)] for t in range(3)))
    return sorted(lines, key=sorted)


def codes_for(r, N):
    if r == 1:
        l = 2
        while len(list(itertools.combinations(range(l), l // 2))) < N:
            l += 1
        fam = [frozenset(c) for c in itertools.combinations(range(l), l // 2)]
    else:
        l = 9
        fam = ag23_lines()
    assert len(fam) >= N and constructions.is_cover_free(fam, r)
    return l, fam[:N]


seed, trials, R = int(sys.argv[1]), int(sys.argv[2]), int(sys.argv[3])
rng = random.Random(seed)
bad = 0; hist = {}; ratio = []
for t in range(trials):
    cols = [frozenset({'a'}), frozenset({'b'}), frozenset({'a', 'b'})][:rng.choice([2, 2, 3])]
    cap = 10 if R == 1 else 12
    V = list(range(rng.randint(cap, 2 * cap)))
    col = {v: set(rng.choice(cols)) for v in V}
    col[0] = set(cols[0])
    banks = {}
    for v in V:
        banks.setdefault(frozenset(col[v]), []).append(v)
    if any(len(b) > cap for b in banks.values()):
        continue
    Y = ['y%d' % i for i in range(rng.randint(2, 4))]
    tr = {}
    for y in Y:
        for b, vs in banks.items():
            for v in rng.sample(vs, min(R, len(vs), rng.randint(0, R))):
                tr[(v, y)] = {rng.choice(V)}
    F = pfdm.mk(V, {0}, Y, tr, col)
    codes = {}
    for b, vs in banks.items():
        l, fam = codes_for(R, len(vs))
        codes[b] = (l, dict(zip(vs, fam)))
    Ft, code = constructions.compress(F, codes)
    ratio.append((len(V), len(Ft['V'])))
    st, i0, succ, cls = pfdm.det(Ft)
    reachF = set(pfdm.det(F)[0])
    okstruct = True
    for S, c in zip(st, cls):
        if 'J' in S:
            if c != frozenset(F['C']):
                okstruct = False
        else:
            us = [v for v in V if set(code[v]) == set(S)]
            if len(us) != 1 or frozenset({us[0]}) not in reachF or c != frozenset(col[us[0]]):
                okstruct = False
    m1 = pfdm.min_sat(F)
    m2 = pfdm.min_sat(Ft)
    e = True
    for k in (1, 2):
        if k ** (k * len(Y)) <= 5000:
            e = e and (sim_exists_enum(Ft, k) == (m1 <= k))
    if not (okstruct and m1 == m2 and e):
        bad += 1; print('BAD', t, okstruct, m1, m2, e)
    hist[m1] = hist.get(m1, 0) + 1
print('R', R, 'instances', sum(hist.values()), 'bad', bad, 'min distribution', sorted(hist.items()))
print('(|V(F)|, |V(F~)|) examples', ratio[:10], 'compressing instances:', sum(1 for a, b in ratio if b < a))
