"""Theorem A (alphabet-sensitive exact algorithm), written from scratch.

min(F) <= k  iff  some complete transition function delta : [k] x Y -> [k] with initial state 0
admits, for every state q, a colour common to all C(F,S) over the pairs (S,q) of the product
Det(F) x delta reachable from (V0, 0).

Running time O(k^(k|Y|) * k * D * |Y|) after computing Det(F) (D info states).
This file uses only its own subset construction (no import of pfdm.py) so that it is an
independent decider.
"""
import itertools


def det_own(V0, Y, tr):
    S0 = frozenset(V0)
    if not S0:
        return [], {}
    idx = {S0: 0}
    st = [S0]
    succ = {}
    i = 0
    while i < len(st):
        S = st[i]
        for y in Y:
            T = set()
            for v in S:
                T |= tr.get((v, y), set())
            T = frozenset(T)
            if T:
                if T not in idx:
                    idx[T] = len(st)
                    st.append(T)
                succ[(i, y)] = idx[T]
        i += 1
    return st, succ


def feasible(delta, k, Y, st, succ, colsets, allC):
    """delta: tuple indexed by q*|Y|+yi. Return True iff product test passes."""
    adm = [None] * k
    seen = set()
    stack = [(0, 0)]
    seen.add((0, 0))
    while stack:
        i, q = stack.pop()
        a = colsets[i] if adm[q] is None else (adm[q] & colsets[i])
        if not a:
            return False
        adm[q] = a
        for yi, y in enumerate(Y):
            j = succ.get((i, y))
            if j is None:
                continue
            p = (j, delta[q * len(Y) + yi])
            if p not in seen:
                seen.add(p)
                stack.append(p)
    return True


def sim_exists_enum(F, k):
    Y = list(F['Y'])
    st, succ = det_own(F['V0'], Y, F['tr'])
    if not st:
        return True
    colsets = []
    for S in st:
        c = set()
        for v in S:
            c |= F['col'][v]
        colsets.append(frozenset(c))
    allC = frozenset(F['C'])
    for delta in itertools.product(range(k), repeat=k * len(Y)):
        if feasible(delta, k, Y, st, succ, colsets, allC):
            return True
    return False


def min_enum(F, kmax):
    for k in range(1, kmax + 1):
        if sim_exists_enum(F, k):
            return k
    return None
