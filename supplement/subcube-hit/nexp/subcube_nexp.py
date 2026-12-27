"""NEXP-hardness of SUBCUBE-HIT: Exp-Tiling -> SUBCUBE-HIT (Theorem N1 in README.md).
From scratch.  Two independent constructions of the pattern family:
  family_semantic(inst): from the definition (enumerates cells and neighbour pairs);
  NFA(inst):            a layered automaton that only tracks O(1) parity/flag bits, a
                        position counter, the clause/gadget id and the sub-address k.
and two exact computations of h:
  h_reduced: exact via the domination lemma (8 candidate points per address), MaxSAT (RC2);
  h_full:    all 2^m points as candidates (tiny case only), SAT with cardinality.
usage: python3 subcube_nexp.py SEED COUNT n maxtiles [full]"""
import sys, random, itertools
from pysat.examples.rc2 import RC2
from pysat.formula import WCNF
from pysat.solvers import Cadical153
from pysat.card import CardEnc, EncType

T0, T1 = '11*', '1*1'                 # literal tests "bit=0", "bit=1" on a 3-bit block
GADGET = ['0**', '1**', '*0*', '*1*', '**0', '**1', '*01']
LIT = {0: T0, 1: T1}

def gray(x, n): return format(x ^ (x >> 1), '0%db' % n) if n else ''

class Inst:
    def __init__(s, d, Rh, Rv, t0, n):
        s.d, s.Rh, s.Rv, s.t0, s.n = d, set(Rh), set(Rv), t0, n
        bits = max(1, (d - 1).bit_length())
        s.b = 1
        while s.b < bits: s.b *= 2
        s.beta = s.b.bit_length() - 1
        s.m = 2 * n + s.beta + 12 * s.b
    def code(s, t): return [(t >> (s.b - 1 - k)) & 1 for k in range(s.b)]
    def blk(s, px, py, k): return ((px * 2 + py) * s.b + k)
    def kstr(s, k): return format(k, '0%db' % s.beta) if s.beta else ''

def data(inst, assign):
    """assign: dict block-index -> 3-char string; others '***'"""
    return ''.join(assign.get(i, '***') for i in range(4 * inst.b))

def family_semantic(inst):
    n, b, N = inst.n, inst.b, 2 ** inst.n
    fam = set()
    for x in range(N):
        for y in range(N):
            for k in range(b):
                a = gray(x, n) + gray(y, n) + inst.kstr(k)
                act = inst.blk(x % 2, y % 2, k)
                for g in GADGET:
                    fam.add(a + data(inst, {i: ('111' if i != act else g) for i in range(4 * b)}))
    c0 = inst.code(inst.t0)
    for k in range(b):
        fam.add(gray(0, n) * 2 + inst.kstr(k) + data(inst, {inst.blk(0, 0, k): LIT[c0[k]]}))
    def sub(u, v): return ''.join(p if p == q else '*' for p, q in zip(u, v))
    for x in range(N):
        for y in range(N):
            for t in range(2 ** b):
                if t < inst.d: continue
                c = inst.code(t)
                fam.add(gray(x, n) + gray(y, n) + '*' * inst.beta +
                        data(inst, {inst.blk(x % 2, y % 2, k): LIT[1 - c[k]] for k in range(b)}))
    forb_h = [(t, u) for t in range(inst.d) for u in range(inst.d) if (t, u) not in inst.Rh]
    forb_v = [(t, u) for t in range(inst.d) for u in range(inst.d) if (t, u) not in inst.Rv]
    for x in range(N - 1):
        for y in range(N):
            for (t, u) in forb_h:
                ct, cu = inst.code(t), inst.code(u); A = {}
                for k in range(b):
                    A[inst.blk(x % 2, y % 2, k)] = LIT[1 - ct[k]]
                    A[inst.blk((x + 1) % 2, y % 2, k)] = LIT[1 - cu[k]]
                fam.add(sub(gray(x, n), gray(x + 1, n)) + gray(y, n) + '*' * inst.beta + data(inst, A))
    for x in range(N):
        for y in range(N - 1):
            for (t, u) in forb_v:
                ct, cu = inst.code(t), inst.code(u); A = {}
                for k in range(b):
                    A[inst.blk(x % 2, y % 2, k)] = LIT[1 - ct[k]]
                    A[inst.blk(x % 2, (y + 1) % 2, k)] = LIT[1 - cu[k]]
                fam.add(gray(x, n) + sub(gray(y, n), gray(y + 1, n)) + '*' * inst.beta + data(inst, A))
    return fam

# ---------------- the NFA (syntactic construction) ----------------
# Each branch is a DFA whose state is (pos, info); info holds only O(1) bits plus the
# sub-address k (< b values).  The address part of an edge pattern is checked against the
# regular expression  {0,1}^{n-1-j} * (1 0^{j-1} if j>=1)  (Gray-code edge characterisation).
def branches(inst):
    n, b, beta, m = inst.n, inst.b, inst.beta, inst.m
    D0 = 2 * n + beta
    def blockpos(pos):  # pos >= D0 -> (block, offset)
        r = pos - D0; return r // 3, r % 3
    def unblk(i):  # block index -> (px,py,k)
        k = i % b; q = i // b; return q // 2, q % 2, k
    out = []
    # info for no-star address parts: (px, py, kval)
    def plain_addr(pos, sym, info, kstar):
        px, py, kv = info
        if pos < n:
            if sym == '*': return None
            return (px ^ int(sym), py, kv)
        if pos < 2 * n:
            if sym == '*': return None
            return (px, py ^ int(sym), kv)
        if kstar: return info if sym == '*' else None
        if sym == '*': return None
        return (px, py, kv * 2 + int(sym))
    # gadget branches
    for g in GADGET:
        def step(pos, sym, info, g=g):
            if pos < D0: return plain_addr(pos, sym, info, False)
            i, o = blockpos(pos); px, py, kv = info
            want = g if unblk(i) == (px, py, kv) else '111'
            return info if sym == want[o] else None
        out.append(('gad', step, (0, 0, 0)))
    # unit clauses at the origin (one branch per k: the address is fixed)
    c0 = inst.code(inst.t0)
    for k in range(b):
        kb = inst.kstr(k)
        def step(pos, sym, info, k=k, kb=kb):
            if pos < 2 * n: return info if sym == '0' else None
            if pos < D0: return info if sym == kb[pos - 2 * n] else None
            i, o = blockpos(pos)
            want = LIT[c0[k]] if unblk(i) == (0, 0, k) else '***'
            return info if sym == want[o] else None
        out.append(('unit', step, (0, 0, 0)))
    # cell clauses
    for t in range(inst.d, 2 ** b):
        c = inst.code(t)
        def step(pos, sym, info, c=c):
            if pos < D0: return plain_addr(pos, sym, info, True)
            i, o = blockpos(pos); px, py, kv = info; bx, by, k = unblk(i)
            want = LIT[1 - c[k]] if (bx, by) == (px, py) else '***'
            return info if sym == want[o] else None
        out.append(('cell', step, (0, 0, 0)))
    # edge clauses.  info = (phase, piL, pother, kv) where along the starred axis
    # phase: 0 before star, 1 just after star (need '1' if any bits remain), 2 need zeros, 3 done
    def edge_branch(horiz, t, u):
        ct, cu = inst.code(t), inst.code(u)
        lo, hi = (0, n) if horiz else (n, 2 * n)
        def step(pos, sym, info):
            ph, piL, po, kv = info
            if pos < D0:
                if lo <= pos < hi:
                    last = (pos == hi - 1)
                    if ph == 0:
                        if sym == '*': return (3 if last else 1, 0 if last else 1, po, kv)
                        return (0, piL, po, kv) if not last else None
                    if ph == 1: return (2, piL, po, kv) if sym == '1' else None
                    if ph == 2: return info if sym == '0' else None
                    return None
                if pos < 2 * n:   # the other axis: plain bits, track parity
                    if sym == '*': return None
                    return (ph, piL, po ^ int(sym), kv)
                return info if sym == '*' else None
            if ph not in (2, 3): return None
            i, o = blockpos(pos); bx, by, k = unblk(i)
            if horiz:
                L, R = (piL, po), (1 - piL, po); here = (bx, by)
            else:
                L, R = (po, piL), (po, 1 - piL); here = (bx, by)
            if here == L: want = LIT[1 - ct[k]]
            elif here == R: want = LIT[1 - cu[k]]
            else: want = '***'
            return info if sym == want[o] else None
        return step
    for (t, u) in [(t, u) for t in range(inst.d) for u in range(inst.d) if (t, u) not in inst.Rh]:
        out.append(('h', edge_branch(True, t, u), (0, 0, 0, 0)))
    for (t, u) in [(t, u) for t in range(inst.d) for u in range(inst.d) if (t, u) not in inst.Rv]:
        out.append(('v', edge_branch(False, t, u), (0, 0, 0, 0)))
    return out

def nfa_language(inst):
    """explicit layered NFA: states (branch, pos, info).  Returns (language, #states)."""
    m = inst.m; lang = set(); states = set()
    for bi, (typ, step, init) in enumerate(branches(inst)):
        layer = {init: ['']}
        states.add((bi, 0, init))
        for pos in range(m):
            nxt = {}
            for info, words in layer.items():
                for sym in '01*':
                    j = step(pos, sym, info)
                    if j is None: continue
                    states.add((bi, pos + 1, j))
                    nxt.setdefault(j, []).extend(w + sym for w in words)
            layer = nxt
        for info, words in layer.items():
            lang.update(words)
    return lang, len(states)

def nfa_size(inst):
    m = inst.m; states = 0
    for bi, (typ, step, init) in enumerate(branches(inst)):
        layer = {init}; states += 1
        for pos in range(m):
            nxt = set()
            for info in layer:
                for sym in '01*':
                    j = step(pos, sym, info)
                    if j is not None: nxt.add(j)
            states += len(nxt); layer = nxt
    return states

# ---------------- exact hitting numbers ----------------
def consistent(p, s): return all(c == '*' or c == x for c, x in zip(p, s))

def addresses(inst):
    n, N = inst.n, 2 ** inst.n
    for x in range(N):
        for y in range(N):
            for k in range(inst.b):
                yield (x, y, k), gray(x, n) + gray(y, n) + inst.kstr(k)

def candidates(inst):
    pts = []
    for (x, y, k), a in addresses(inst):
        act = inst.blk(x % 2, y % 2, k)
        for w in itertools.product('01', repeat=3):
            pts.append(a + ''.join(''.join(w) if i == act else '111' for i in range(4 * inst.b)))
    return pts

def h_exact(fam, pts):
    fam = list(fam); idx = {p: i + 1 for i, p in enumerate(pts)}
    w = WCNF()
    for p in fam:
        cl = [idx[s] for s in pts if consistent(p, s)]
        w.append(cl)
    for v in range(1, len(pts) + 1): w.append([-v], weight=1)
    with RC2(w) as r:
        mdl = r.compute()
        return None if mdl is None else sum(1 for v in mdl if v > 0)

def h_full_atmost(inst, fam, K):
    """is there a hitting set of size <= K among ALL 2^m points?"""
    m = inst.m; pts = [''.join(t) for t in itertools.product('01', repeat=m)]
    idx = {p: i + 1 for i, p in enumerate(pts)}
    s = Cadical153()
    for p in fam:
        stars = [i for i, c in enumerate(p) if c == '*']
        cl = []
        for bits in itertools.product('01', repeat=len(stars)):
            q = list(p)
            for i, c in zip(stars, bits): q[i] = c
            cl.append(idx[''.join(q)])
        s.add_clause(cl)
    enc = CardEnc.atmost(lits=list(range(1, len(pts) + 1)), bound=K, top_id=len(pts), encoding=EncType.seqcounter)
    for c in enc.clauses: s.add_clause(c)
    r = s.solve(); s.delete(); return r

def tiling_exists(inst):
    N = 2 ** inst.n; grid = {}
    cells = [(x, y) for y in range(N) for x in range(N)]
    def rec(i):
        if i == len(cells): return True
        x, y = cells[i]
        for t in range(inst.d):
            if (x, y) == (0, 0) and t != inst.t0: continue
            if x > 0 and (grid[(x - 1, y)], t) not in inst.Rh: continue
            if y > 0 and (grid[(x, y - 1)], t) not in inst.Rv: continue
            grid[(x, y)] = t
            if rec(i + 1): return True
        return False
    return rec(0)

def rand_inst(rng, n, maxd):
    d = rng.randint(1, maxd)
    pairs = [(t, u) for t in range(d) for u in range(d)]
    ph, pv = rng.random(), rng.random()
    Rh = [p for p in pairs if rng.random() < ph]; Rv = [p for p in pairs if rng.random() < pv]
    return Inst(d, Rh, Rv, rng.randrange(d), n)

if __name__ == '__main__':
    seed, cnt, n, maxd = map(int, sys.argv[1:5]); full = len(sys.argv) > 5
    rng = random.Random(seed); stats = {True: 0, False: 0}
    for it in range(cnt):
        inst = rand_inst(rng, n, maxd)
        fam = family_semantic(inst)
        lang, nst = nfa_language(inst)
        assert lang == fam, ('NFA language differs', len(lang), len(fam), list(fam ^ lang)[:3])
        assert all(len(p) == inst.m for p in fam)
        K = 2 * (4 ** n) * inst.b
        h = h_exact(fam, candidates(inst))
        te = tiling_exists(inst)
        assert h >= K and ((h == K) == te), (h, K, te)
        msg = ''
        if full:
            a = h_full_atmost(inst, fam, K); bb = h_full_atmost(inst, fam, K - 1)
            assert a == te and not bb; msg = f' full2^m: atmostK={a} atmostK-1={bb}'
        stats[te] += 1
        print(f'n={n} d={inst.d} b={inst.b} m={inst.m} |fam|={len(fam)} NFA states={nst} K={K} h={h} tiling={te}{msg}', flush=True)
    print(f'OK: {cnt} instances (tiling exists: {stats[True]}, not: {stats[False]}); NFA language == semantic family; h>=K always; h==K iff tiling exists')
