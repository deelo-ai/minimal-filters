"""NTM -> square tiling with an origin tile (Lemma 2.2 of proof.md), from scratch,
tested on toy machines with a SAT-based tiling solver.

Machine: one tape, cell 0 holds the end marker '>', input x in cells 1..N, blank '_'.
delta: dict (q, sym) -> list of (q', sym', D) with D in 'LRS'.  Conventions (Lemma 2.2):
 start state 'qs' with delta('qs','>') = [(q0,'>','R')];  on '>' every move is R and writes '>';
 'qa' loops with S; 'qr' has no move; every branch halts within tau steps.
"""
import itertools
from pysat.solvers import Cadical153


def tiles_of(M, x):
    Gamma, Q, delta = M['Gamma'], M['Q'], M['delta']
    N = len(x)
    T = []
    marks = [None] + [(side, q) for side in 'LR' for q in Q]
    for sym in Gamma:
        for head in [None] + Q:
            acts = [None] if head is None else delta.get((head, sym), [])
            for act in acts:
                for mark in marks:
                    for label in [None] + list(range(N + 1)) + ['B']:
                        if label == 0 and not (sym == '>' and head == 'qs'): continue
                        if isinstance(label, int) and label >= 1 and not (sym == x[label - 1] and head is None): continue
                        if label == 'B' and not (sym == '_' and head is None): continue
                        if label is None and head == 'qs': continue
                        if sym == '>' and mark is not None and mark[0] == 'L': continue  # column 0 has no left neighbour
                        T.append((sym, head, act, mark, label))
    t0 = [t for t in T if t[4] == 0 and t[3] is None][0]
    def rh(l, r):
        # head moving R in l  <->  mark ('L', q') in r
        lR = l[1] is not None and l[2][2] == 'R'
        if lR != (r[3] is not None and r[3][0] == 'L'): return False
        if lR and r[3][1] != l[2][0]: return False
        rL = r[1] is not None and r[2][2] == 'L'
        if rL != (l[3] is not None and l[3][0] == 'R'): return False
        if rL and l[3][1] != r[2][0]: return False
        a, b = l[4], r[4]
        if a is None: return b is None
        if a == 'B': return b == 'B'
        if a < N: return b == a + 1
        return b == 'B'
    def rv(lo, up):
        if up[4] is not None: return False
        sym = lo[2][1] if lo[1] is not None else lo[0]
        if up[0] != sym: return False
        nh = None
        if lo[3] is not None: nh = lo[3][1]
        if lo[1] is not None and lo[2][2] == 'S': nh = lo[2][0]
        return up[1] == nh
    Rh = {(a, b) for a in T for b in T if rh(a, b)}
    Rv = {(a, b) for a in T for b in T if rv(a, b)}
    return T, t0, Rh, Rv


def tiling_exists(n, T, t0, Rh, Rv):
    W = 2 ** n
    idx = {}
    def v(x, y, t):
        return idx.setdefault((x, y, t), len(idx) + 1)
    cls = []
    aux = []
    for x in range(W):
        for y in range(W):
            lits = [v(x, y, t) for t in range(len(T))]
            cls.append(lits)
            aux.append(lits)
    cls.append([v(0, 0, T.index(t0))])
    from pysat.card import CardEnc, EncType
    top = len(idx) + 1
    for lits in aux:
        enc = CardEnc.atmost(lits=lits, bound=1, top_id=top, encoding=EncType.seqcounter)
        cls += enc.clauses
        top = max(top, enc.nv) + 1
    for i, a in enumerate(T):
        okh = [j for j, b in enumerate(T) if (a, b) in Rh]
        okv = [j for j, b in enumerate(T) if (a, b) in Rv]
        for x in range(W):
            for y in range(W):
                if x + 1 < W: cls.append([-v(x, y, i)] + [v(x + 1, y, j) for j in okh])
                if y + 1 < W: cls.append([-v(x, y, i)] + [v(x, y + 1, j) for j in okv])
    with Cadical153(bootstrap_with=cls) as S:
        return S.solve()


def run_ntm(M, x, steps):
    """does some branch accept within `steps` steps? (direct simulation)"""
    tape = ['>'] + list(x)
    frontier = {('qs', 0, tuple(tape))}
    for _ in range(steps + 1):
        new = set()
        for q, h, tp in frontier:
            if q == 'qa': return True
            tp = list(tp)
            if h >= len(tp): tp += ['_'] * (h - len(tp) + 1)
            for (q2, s2, D) in M['delta'].get((q, tp[h]), []):
                t2 = tp[:]; t2[h] = s2
                h2 = h + {'L': -1, 'R': 1, 'S': 0}[D]
                assert h2 >= 0
                new.add((q2, h2, tuple(t2)))
        frontier = new
    return False


def machine_exists_one():
    """nondeterministically pick a cell; accept iff it holds '1'."""
    Q = ['qs', 'q0', 'qc', 'qa', 'qr']
    d = {('qs', '>'): [('q0', '>', 'R')], ('q0', '>'): [('q0', '>', 'R')]}
    for s in '01':
        d[('q0', s)] = [('q0', s, 'R'), ('qc', s, 'S')]
        d[('qc', s)] = [('qa', s, 'S')] if s == '1' else [('qr', s, 'S')]
    d[('q0', '_')] = [('qr', '_', 'S')]
    for s in '>01_':
        d[('qa', s)] = [('qa', s, 'S')]
    return {'Gamma': ['>', '0', '1', '_'], 'Q': Q, 'delta': d}


def machine_last_equals_first():
    """deterministic, moves both ways: accept iff x nonempty and last symbol == first.
    reads x1, remembers it, walks right to the blank, steps left, compares, and on
    success walks back left to the end marker before accepting (exercises L moves)."""
    Q = ['qs', 'q0', 'r0', 'r1', 'c0', 'c1', 'back', 'qa', 'qr']
    d = {('qs', '>'): [('q0', '>', 'R')]}
    d[('q0', '_')] = [('qr', '_', 'S')]
    for s in '01':
        d[('q0', s)] = [('r' + s, s, 'R')]
        for m in '01':
            d[('r' + m, s)] = [('r' + m, s, 'R')]
            d[('c' + m, s)] = [('back', s, 'L')] if s == m else [('qr', s, 'S')]
        d[('back', s)] = [('back', s, 'L')]
    for m in '01':
        d[('r' + m, '_')] = [('c' + m, '_', 'L')]
    d[('back', '>')] = [('qa', '>', 'R')]
    for s in '>01_':
        d[('qa', s)] = [('qa', s, 'S')]
    return {'Gamma': ['>', '0', '1', '_'], 'Q': Q, 'delta': d}


if __name__ == '__main__':
    import sys
    cnt = 0
    for name, M, tau in [('exists-one', machine_exists_one(), lambda N: N + 3),
                         ('last=first', machine_last_equals_first(), lambda N: 2 * N + 4)]:
        for N in range(0, 4):
            for x in itertools.product('01', repeat=N):
                x = ''.join(x)
                n = 1
                while 2 ** n < 2 * tau(N) + N + 2: n += 1   # Lemma 2.2: W >= 2*tau + N + 2
                T, t0, Rh, Rv = tiles_of(M, x)
                til = tiling_exists(n, T, t0, Rh, Rv)
                acc = run_ntm(M, x, tau(N))
                assert til == acc, (name, x, til, acc)
                cnt += 1
                print(name, repr(x), 'grid', 2 ** n, '|T|=', len(T), 'tiling', til, 'accepts', acc)
    print('all', cnt, 'cases agree')
