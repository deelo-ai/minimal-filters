"""Test the 3-state scheme D(p,q,mp): Y(out p) -c-> Z(out q) -c-> Y ; Y -o-> X(out mp) -o-> Y ;
Z -o-> X ; X -c-> Z (only after an initial odd o-run).  Verify by product search over (belief, state)."""
import sys, random, itertools
from nopair_exact import world, beliefs, connected, indep
def verify(n, succ, p, q, mp):
    L, d = beliefs(n, succ)
    T = {('Y','c'):'Z', ('Z','c'):'Y', ('Y','o'):'X', ('X','o'):'Y', ('Z','o'):'X', ('X','c'):'Z'}
    out = {'Y': p, 'Z': q, 'X': mp}
    seen = {(0, 'Y')}; st = [(0, 'Y')]
    while st:
        b, s = st.pop()
        if out[s] not in L[b]: return False
        for y, b2 in d[b].items():
            nxt = (b2, T[s, y])
            if nxt not in seen: seen.add(nxt); st.append(nxt)
    return True
def scheme_ok(ns, E, P, multi=None):
    n, succ = world(ns, E, P, multi)
    for p in P:
        for q in succ['c'][p]:
            for mp in succ['o'][p]:
                if verify(n, succ, p, q, mp): return True
    return False
if __name__ == '__main__':
    from collections import Counter
    res = Counter(); bad = []
    if sys.argv[1] == 'exh':
        for ns in range(2, int(sys.argv[2]) + 1):
            pairs = list(itertools.combinations(range(ns), 2))
            for m in range(len(pairs) + 1):
                for E in itertools.combinations(pairs, m):
                    if not connected(ns, E): continue
                    for r in range(1, ns):
                        for P in itertools.combinations(range(ns), r):
                            if not indep(set(P), E): continue
                            ok = scheme_ok(ns, E, P); res[(ns, ok)] += 1
                            if not ok: bad.append((ns, E, P))
    print(dict(res)); print(len(bad)); [print(b) for b in bad[:10]]
