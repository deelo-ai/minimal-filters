"""Track sso-hard, deepening: unambiguous spines.
From-scratch utilities:
  spine_of_F(F)          : the spine P of the reduction filter (Section U of README.md)
  probe_spine(F,P)       : F^P  (probes only from spine vertices)  -> 2 colours
  compress_all(F)        : F^2  (probes from all vertices; Lemma 7.1)
  binz(G, P, restrict)   : Bin(G) of pfdm.tex (restrict=False) or Bin'(G) (a-edge to X only from spine)
  same_spec(F1,F2)       : L(F1)=L(F2) and C(F1,s)=C(F2,s) for all s   (joint subset construction)
  spine_exact(F,P)       : every non-empty reached set meets P in exactly one vertex
  unambiguous(F,fin)     : NFA (F, final states fin) has <= 1 accepting run per word (square automaton test)
"""
import sys, os
sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), '..'))
from sso_red import Filter
from collections import deque


def reach_sets(F):
    Y = sorted(F.Y, key=str)
    s0 = frozenset(F.V0)
    seen = {s0}; dq = deque([s0])
    while dq:
        S = dq.popleft()
        for y in Y:
            P = F.post(S, y)
            if P and P not in seen:
                seen.add(P); dq.append(P)
    return seen


def spine_of_F(F):
    P = set()
    for v in F.col:
        kind = v[0]
        if kind in ('t', 'qp', 'sD', 'tag', 'sJ', 'u', 'sink'):
            P.add(v)
    return P


def probe_spine(F, P):
    G = Filter()
    cols = sorted(set(F.col.values()))
    for v in F.col:
        G.add(v, '0')
    G.add('ONE', '1'); G.add('ZERO', '0')
    G.V0 = set(F.V0)
    for (v, y), ws in F.tr.items():
        for w in ws:
            G.t(v, y, w)
    for v in P:
        for c in cols:
            G.t(v, '!' + c, 'ONE' if F.col[v] == c else 'ZERO')
    return G, set(P) | {'ONE', 'ZERO'}


def compress_all(F):
    return probe_spine(F, set(F.col))[0]


def binz(G, P, restrict, g0='0', g1='1'):
    """Construction con:bin of pfdm.tex; restrict=True gives Bin' (a-edges into X only from spine)."""
    Ys = sorted(G.Y, key=str)
    m = len(Ys) + 1
    B = Filter()
    for v in G.col:
        for io in (0, 1):
            for j in range(m):
                B.add((v, io, j), G.col[v] if j == 0 else g0)
    B.add('X', g1); B.add("X'", g1)
    B.V0 = {(v, 0, 0) for v in G.V0}
    succ = {}
    for (v, y), ws in G.tr.items():
        succ.setdefault(v, {})[y] = ws
    for v in G.col:
        for io in (0, 1):
            for j in range(m - 1):
                B.t((v, io, j), 'a', (v, io, j + 1))
            if (not restrict) or v in P:
                B.t((v, io, m - 1), 'a', 'X')
            for j, y in enumerate(Ys):
                for w in succ.get(v, {}).get(y, ()):
                    B.t((v, io, j), 'b', (w, 0, 0))
        B.t((v, 0, m - 1), 'b', (v, 1, 0))
    B.t('X', 'a', "X'")
    PB = {(v, io, j) for v in P for io in (0, 1) for j in range(m)} | {'X', "X'"}
    return B, PB, m


def same_spec(F1, F2):
    Y = sorted(F1.Y | F2.Y, key=str)
    s0 = (frozenset(F1.V0), frozenset(F2.V0))
    seen = {s0}; dq = deque([s0]); n = 0
    while dq:
        A, B = dq.popleft(); n += 1
        if bool(A) != bool(B):
            return False, ('lang', A, B)
        if {F1.col[v] for v in A} != {F2.col[v] for v in B}:
            return False, ('col', A, B)
        for y in Y:
            A2, B2 = F1.post(A, y), F2.post(B, y)
            if (A2 or B2) and (A2, B2) not in seen:
                seen.add((A2, B2)); dq.append((A2, B2))
    return True, n


def spine_exact(F, P):
    for S in reach_sets(F):
        if len(S & P) != 1:
            return False, S
    return True, None


def unambiguous(F, fin):
    """Square-automaton test: is there a word with two distinct runs from V0 ending in fin?"""
    succ = {}
    for (v, y), ws in F.tr.items():
        succ.setdefault(v, {})[y] = ws
    start = [((u, v), u != v) for u in F.V0 for v in F.V0]
    seen = set(start); dq = deque(start)
    while dq:
        (u, v), off = dq.popleft()
        if off and u in fin and v in fin:
            return False
        su, sv = succ.get(u, {}), succ.get(v, {})
        for y in su:
            if y in sv:
                for u2 in su[y]:
                    for v2 in sv[y]:
                        st = ((u2, v2), off or u2 != v2)
                        if st not in seen:
                            seen.add(st); dq.append(st)
    return True
