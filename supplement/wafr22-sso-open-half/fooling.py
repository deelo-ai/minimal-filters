"""Generic extended fooling sets for R1 simulation (sound for smo/sso/ssoL alike).
Element: (x, y) with x y in L(F). Pair incompatible if x_l y_l' in L(F) with colour set disjoint from that of x_l' y_l', or symmetric.
Lemma: |V(F')| >= |P|; and if |V(F')| = |P| then WLOG vertex l is in V'(x_l) and has a y_l-path (relabeling)."""
def run(F, s):
    q = F['q0']
    for a in s:
        if (q, a) not in F['d']: return None
        q = F['d'][(q, a)]
    return q
def incompatible(F, l1, l2):
    for (x, y), (x2, y2) in ((l1, l2), (l2, l1)):
        a = run(F, x + y2); b = run(F, x2 + y2)
        if a is not None and b is not None and not (F['col'][a] & F['col'][b]): return True
    return False
def verify(F, P):
    for l in P: assert run(F, l[0] + l[1]) is not None, l
    for i in range(len(P)):
        for j in range(i + 1, len(P)):
            if not incompatible(F, P[i], P[j]): return (P[i], P[j])
    return None
def hint_clauses(P):
    def f(enc):
        cl = []
        for l, (x, y) in enumerate(P):
            cl += enc.survive_through(x, l, y)
        return cl
    return f
