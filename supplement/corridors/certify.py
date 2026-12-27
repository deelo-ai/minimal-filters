"""Chain-orbit certificate for lower bounds on min(F) (Lemma 3 of statecx.md).

If (a) every two incomparable reachable info states are F-incompatible, then every
block Phi(q) of a deterministic simulator is a chain of Reach(F); if moreover
(b) every chain K of Reach(F) with |K| = L >= 2 has at least T distinct length-L images
K.w (w in Y*), then min(F) >= min(|Reach(F)|, T).
This script checks (a) exactly (BFS over pairs) and computes T exactly.
"""
import sys, itertools
from collections import deque
from core import reach, post, colours


def incompatible_pairs(trans, col, states):
    """Return set of frozenset pairs {S,T} (masks) that are F-incompatible."""
    m = len(trans)
    # backward fixpoint: pair (S,T) incompatible iff C(S)&C(T)==0 or some y with Sy,Ty nonempty and (Sy,Ty) incompatible
    sset = states
    inc = set()
    pairs = [(S, T) for i, S in enumerate(sset) for T in sset[i + 1:]]
    succ = {}
    for (S, T) in pairs:
        if colours(col, S) & colours(col, T) == 0:
            inc.add((S, T))
    changed = True
    while changed:
        changed = False
        for (S, T) in pairs:
            if (S, T) in inc:
                continue
            for y in range(m):
                A, B = post(trans[y], S), post(trans[y], T)
                if A and B and A != B and ((A, B) in inc or (B, A) in inc):
                    inc.add((S, T))
                    changed = True
                    break
    return inc


def chains_of(states, L):
    st = sorted(states, key=lambda S: bin(S).count('1'))
    res = []

    def ext(ch):
        if len(ch) == L:
            res.append(tuple(ch))
            return
        last = ch[-1]
        for T in st:
            if T != last and T & last == last:
                ext(ch + [T])
    for S in st:
        ext([S])
    return res


def orbit_size(trans, K):
    L = len(K)
    seen = {K}
    dq = deque([K])
    while dq:
        X = dq.popleft()
        for t in trans:
            Y = tuple(post(t, S) for S in X)
            if all(Y) and len(set(Y)) == L and Y not in seen:
                seen.add(Y)
                dq.append(Y)
    return len(seen)


def certify(trans, init, col, verbose=True):
    states, _ = reach(trans, init)
    inc = incompatible_pairs(trans, col, states)
    bad = 0
    for i, S in enumerate(states):
        for T in states[i + 1:]:
            if S & T != S and S & T != T:
                if (S, T) not in inc and (T, S) not in inc:
                    bad += 1
    if bad:
        if verbose:
            print("condition (a) fails for", bad, "incomparable pairs")
        return None
    n = len(col)
    T = None
    for L in range(2, n + 1):
        chs = chains_of(states, L)
        if not chs:
            break
        # orbit sizes: compute min over chains; use SCC shortcut-free exact BFS per chain
        mn = min(orbit_size(trans, K) for K in chs)
        if verbose:
            print("  L=%d: #chains=%d, min orbit=%d" % (L, len(chs), mn))
        T = mn if T is None else min(T, mn)
    bound = len(states) if T is None else min(len(states), T)
    if verbose:
        print("|Reach|=%d, certified lower bound min(F) >= %d" % (len(states), bound))
    return bound


if __name__ == "__main__":
    from family import letters
    n = int(sys.argv[1]); subset = sys.argv[2]; cm = sys.argv[3]
    Lt = letters(n); trans = [Lt[x] for x in subset]
    col = [1 << v for v in range(n)] if cm == "id" else [1] + [2] * (n - 1)
    print("n", n, "letters", subset, "colours", cm)
    certify(trans, 1, col)
