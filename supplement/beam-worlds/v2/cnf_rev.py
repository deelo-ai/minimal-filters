"""coNP-hardness of 'min<=1' for reversible no-aliasing worlds (Theorem R(b)).
phi (3-CNF, n vars, m clauses) -> components: base B, clause cubes Q_j, probe room P."""
import random, sys, itertools
from core2 import F2, info_states, k1
def world(n, clauses, und):
    E = []; col = {}; V0 = []
    lab = lambda k: ('x%d' % k) if und else (('x%d' % k), 1)
    labi = lambda k: ('x%d' % k) if und else (('x%d' % k), -1)
    pi = 'pi' if und else ('pi', 1); pii = 'pi' if und else ('pi', -1)
    def beam(a, z, b, zi):
        E.append((a, z, b)); E.append((b, zi, a))
    B = ('B',); col[B] = {1}; V0.append(B)
    for k in range(n): beam(B, lab(k), B, labi(k))
    P = ('P',); col[P] = {0}; V0.append(P); beam(P, pi, P, pii)
    for j, cl in enumerate(clauses):
        vars_ = [abs(l) - 1 for l in cl]
        for z in itertools.product((0, 1), repeat=3):
            v = ('Q', j, z)
            sat = any((z[i] == 1) == (cl[i] > 0) for i in range(3))
            col[v] = {1} if sat else {0}
            for k in range(n):
                if k in vars_:
                    i = vars_.index(k); z2 = list(z); z2[i] ^= 1; w = ('Q', j, tuple(z2))
                    if und:
                        if z[i] == 0: E.append((v, lab(k), w)); E.append((w, lab(k), v))   # one undirected beam
                    else:
                        E.append((v, lab(k), w))   # beam v->w (and w->v below, from w's side)
                        E.append((w, labi(k), v))
                else:
                    beam(v, lab(k), v, labi(k)) if not und else E.append((v, lab(k), v))
        V0.append(('Q', j, (0, 0, 0)))
    letters = sorted({z for (_, z, _) in E}, key=repr)
    # check: deterministic, reversible, distinct signed labels per room
    succ = {}
    for (a, z, b) in E:
        assert succ.get((a, z), b) == b, 'nondeterministic'; succ[(a, z)] = b
    for (a, z), b in succ.items():
        zi = z if und else (z[0], -z[1])
        assert succ.get((b, zi)) == a, 'not reversible'
    return F2(V0, set(E), col, letters)
def satisfiable(n, clauses):
    return any(all(any((x[abs(l) - 1] == 1) == (l > 0) for l in cl) for cl in clauses)
               for x in itertools.product((0, 1), repeat=n))
if __name__ == '__main__':
    s0, N, und = int(sys.argv[1]), int(sys.argv[2]), sys.argv[3] == 'und'
    bad = 0; cnt = {True: 0, False: 0}; mx = 0
    for i in range(N):
        R = random.Random(s0 * 1000 + i); n = R.randint(3, 5); m = R.randint(1, 4 * n + 4) if s0 < 10 else R.randint(4 * n, 8 * n)
        clauses = []
        for _ in range(m):
            vs = R.sample(range(1, n + 1), 3); clauses.append([v if R.random() < .5 else -v for v in vs])
        F = world(n, clauses, und)
        det = info_states(F, collapse=False); mx = max(mx, len(det[0]))
        sat = satisfiable(n, clauses); cnt[sat] += 1
        if k1(F, det) != (not sat): bad += 1; print('MISMATCH', i)
    print('formulas', N, 'SAT/UNSAT', cnt[True], cnt[False], 'mismatches', bad, 'max info states', mx)
