"""Exact min(U_n) for the universal partial-injection filter U_n (V0=V, all partial injections,
identity colours) via the shape reduction (see statecx_v2.md, Thm B).
A shape is (l_1..l_L ; l_0), l_i>=1, l_0>=0, sum n.  Down-closed Sigma containing (n;0);
cost = sum over shapes maximal in Sigma of n!/(l_0! l_1! ... l_L!).  Solved by weighted MaxSAT."""
import sys, math, itertools
from pysat.examples.rc2 import RC2
from pysat.formula import WCNF
def comps(m):
    if m == 0: yield (); return
    for f in range(1, m + 1):
        for r in comps(m - f): yield (f,) + r
def shapes(n):
    for l0 in range(0, n):
        for c in comps(n - l0): yield (c, l0)
def down1(s):  # one-step weakenings
    c, l0 = s; out = []
    for i in range(len(c)):
        if c[i] >= 2: out.append((c[:i] + (c[i] - 1,) + c[i + 1:], l0 + 1))
    for i in range(len(c) - 1): out.append((c[:i] + (c[i] + c[i + 1],) + c[i + 2:], l0))
    if len(c) >= 2: out.append((c[:-1], l0 + c[-1]))
    return out
def up1(s):  # one-step refinements (insert one set)
    c, l0 = s; out = []
    for i in range(len(c)):
        for a in range(1, c[i]): out.append((c[:i] + (a, c[i] - a) + c[i + 1:], l0))
    for a in range(1, l0 + 1): out.append((c + (a,), l0 - a))
    return out
def mult(s):
    c, l0 = s; r = math.factorial(sum(c) + l0) // math.factorial(l0)
    for x in c: r //= math.factorial(x)
    return r
def solve(n):
    S = list(shapes(n)); X = {s: i + 1 for i, s in enumerate(S)}; M = {s: len(S) + i + 1 for i, s in enumerate(S)}
    w = WCNF()
    w.append([X[((n,), 0)]])
    for s in S:
        for t in down1(s): w.append([-X[s], X[t]])
        w.append([-X[s], M[s]] + [X[t] for t in up1(s)])
        w.append([-M[s]], weight=mult(s))
    with RC2(w) as r:
        m = r.compute(); cost = r.cost
    mx = [s for s in S if m[M[s] - 1] > 0]
    return cost, mx
if __name__ == "__main__":
    for n in range(1, int(sys.argv[1]) + 1):
        cost, mx = solve(n)
        print("n=%d min(U_n)=%d 2^n-1=%d maximal shapes:%s" % (n, cost, 2 ** n - 1, mx if len(mx) < 12 else len(mx)), flush=True)
