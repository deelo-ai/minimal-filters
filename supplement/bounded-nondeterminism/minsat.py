"""Exact test 'is there a deterministic filter with <= K states that output-simulates F'
by SAT over the subset construction Det(F) (from scratch).

Encoding (sound and complete, see proof.md Section 7):
  d[q,y,q']  transition of the (WLOG complete) simulator; exactly one q' per (q,y)
  col[q,c]   colour; exactly one per state (WLOG single output)
  r[X,q]     'pair (X,q) is reachable' (an over-approximation is allowed)
  r[X0,0];  r[X,q] -> not col[q,c] for c not in C(X);  r[X,q] & d[q,y,q'] -> r[Xy,q'].
Optionally `fixed` = list of (string, state) pairs imposing delta'(string) = state; these are
used only together with a fooling set (WLOG renaming, proof.md Section 7)."""
from pysat.solvers import Cadical153
from pysat.card import CardEnc, EncType
from itertools import count


def det_graph(L, col_of):
    """L: dict string -> frozenset of vertices (all of L_I(F)); returns
    (ids, edges, colours, id_of_string)."""
    ids = {}
    for s, X in L.items():
        if X not in ids:
            ids[X] = len(ids)
    edges = {}
    for s, X in L.items():
        if s:
            p = L[s[:-1]]
            edges.setdefault(ids[p], {})[s[-1]] = ids[X]
    colours = {ids[X]: col_of(X) for X in ids}
    sid = {s: ids[X] for s, X in L.items()}
    return ids, edges, colours, sid


def simulate_sat(nD, X0, edges, colours, Cset, Y, K, fixed=()):
    cnt = count(1)
    d = {(q, y, p): next(cnt) for q in range(K) for y in Y for p in range(K)}
    cv = {(q, c): next(cnt) for q in range(K) for c in Cset}
    r = {(X, q): next(cnt) for X in range(nD) for q in range(K)}
    top = next(cnt)
    cls = []
    for q in range(K):
        for y in Y:
            lits = [d[q, y, p] for p in range(K)]
            enc = CardEnc.equals(lits=lits, bound=1, top_id=top, encoding=EncType.pairwise)
            cls += enc.clauses
        cls.append([cv[q, c] for c in Cset])
    cls.append([r[X0, 0]])
    for X in range(nD):
        for q in range(K):
            for c in Cset:
                if c not in colours[X]:
                    cls.append([-r[X, q], -cv[q, c]])
            for y, Z in edges.get(X, {}).items():
                for p in range(K):
                    cls.append([-r[X, q], -d[q, y, p], r[Z, p]])
    # fixed images: we encode delta'(s) = state via a chain of transitions given by
    # pairs (q, y, p) directly
    for (q, y, p) in fixed:
        cls.append([d[q, y, p]])
    with Cadical153(bootstrap_with=cls) as S:
        ok = S.solve()
        model = S.get_model() if ok else None
    if not ok:
        return None
    ms = set(l for l in model if l > 0)
    delta = {(q, y): p for (q, y, p), v in d.items() if v in ms}
    colour = {q: c for (q, c), v in cv.items() if v in ms}
    return delta, colour


def check_simulator(L, col_of, delta, colour, q0=0):
    """independent check of (OS) on every string of L (explicit)."""
    for s in L:
        q = q0
        for y in s:
            q = delta.get((q, y))
            if q is None:
                return False, s
        if colour[q] not in col_of(L[s]):
            return False, s
    return True, None
