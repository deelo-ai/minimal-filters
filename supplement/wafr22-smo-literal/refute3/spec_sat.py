# Independent check of Theorem 1 at the level of the SPECIFICATION TABLE (sec 2.1 of SSO_NEXP.md).
# Builds L(F) and outputs directly as a finite tree (no filter construction, no Lemma 4),
# computes min consistent DFA by SAT, compares with brute-force tileability.
import itertools, sys, random
from pysat.solvers import Cadical153
from pysat.card import CardEnc, EncType

def build(T, H, Vr, t0, n):
    N = 2*n; D = ['h','v']; R = {'h': set(H), 'v': set(Vr)}
    out = {}   # string(tuple) -> output
    def add(s, o):
        s = tuple(s)
        assert out.get(s, o) == o, (s, out.get(s), o)
        out[s] = o
    def succ(x, d):
        i, j = x[:n], x[n:]
        if d == 'h':
            if all(b == 1 for b in i): return None
            v = int(''.join(map(str, i)), 2) + 1
            return tuple(int(c) for c in format(v, '0%db' % n)) + j
        else:
            if all(b == 1 for b in j): return None
            v = int(''.join(map(str, j)), 2) + 1
            return i + tuple(int(c) for c in format(v, '0%db' % n))
    Ent = [('th', t) for t in T] + [('la', d, a) for d in D for a in T] + [('ka', d, b) for d in D for b in T] + [('OL', d) for d in D] + [('OS', d) for d in D]
    for L in range(N+1):
        for p in itertools.product([0,1], repeat=L):
            add(p, ('d', L))
            for r in range(1, L+1): add(p + (('sg', r),), ('b', p[r-1]))
    def cellans(w, cell):
        for r in range(1, N+1): add(w + (('sg', r),), ('b', cell[r-1]))
    for x in itertools.product([0,1], repeat=N):
        x = tuple(x)
        for Z in Ent:  # E
            w = x + (Z,); add(w, 'e'); cellans(w, x)
            add(w + ('?',), ('eta', Z)); add(w + ('rho',), ('om', 1 if Z[0] == 'th' else 0))
        for a in T:
            for d in D:
                x2 = succ(x, d)
                if x2 is not None:  # R5
                    w = x + (('th', a), ('mu', d)); add(w, 'e'); cellans(w, x2)
                    add(w + ('?',), ('eta', ('la', d, a))); add(w + ('rho',), ('om', 0))
                for b in T:
                    w = x + (('la', d, a), ('pi', d, b)); add(w, 'e'); cellans(w, x)  # R6
                    ty = ('ka', d, b) if (a, b) not in R[d] else ('OL', d)
                    add(w + ('?',), ('eta', ty)); add(w + ('rho',), ('om', 0))
                    w = x + (('th', a), ('pi', d, b)); add(w, 'e'); cellans(w, x)  # R7
                    ty = ('ka', d, b) if a == b else ('OS', d)
                    add(w + ('?',), ('eta', ty)); add(w + ('rho',), ('om', 0))
        w = x + ('nat',); add(w, 'e'); cellans(w, x); add(w + ('rho',), ('om', 1))
        if all(b == 0 for b in x): add(w + ('?',), ('eta', ('th', t0)))
        for d in D:
            x2 = succ(x, d)
            for b in T:
                w = x + ('nat', ('pi', d, b)); add(w, 'e'); cellans(w, x); add(w + ('W',), 'bS')
            if x2 is not None:
                w = x + ('nat', ('mu', d)); add(w, 'e'); cellans(w, x2)
                for b in T:
                    w = x + ('nat', ('mu', d), ('pi', d, b)); add(w, 'e'); cellans(w, x2); add(w + ('W',), 'bL')
    # prefix closure check
    for s in out:
        for i in range(len(s)): assert s[:i] in out, s
    return out

def tileable(T, H, Vr, t0, n):
    M = 2**n
    for tau in itertools.product(T, repeat=M*M):
        g = lambda i, j: tau[i*M+j]
        if g(0,0) != t0: continue
        if all((g(i,j), g(i+1,j)) in H for i in range(M-1) for j in range(M)) and \
           all((g(i,j), g(i,j+1)) in Vr for i in range(M) for j in range(M-1)):
            return True
    return False

def min_le(out, k, fool=None):
    nodes = sorted(out, key=len); idx = {s: i for i, s in enumerate(nodes)}
    children = {}
    for s in nodes:
        if s: children.setdefault(s[:-1], []).append(s)
    # suffix maps for compatibility: incompatible if some w with s+w,t+w both in out and differing outputs
    def compatible(s, t):
        stack = [()]
        while stack:
            w = stack.pop()
            if out[s+w] != out[t+w]: return False
            for c in children.get(s+w, []):
                y = c[-1]
                if t+w+(y,) in out: stack.append(w+(y,))
        return True
    if fool is None:
        # greedy fooling set: pairwise incompatible
        fool = []
        for s in nodes:
            if all(not compatible(s, f) for f in fool): fool.append(s)
    else:
        for a, b in itertools.combinations(fool, 2): assert not compatible(a, b)
    if len(fool) > k: return False, len(fool), 'fooling set exceeds k'
    vid = [0]
    def nv():
        vid[0] += 1; return vid[0]
    cls = []
    X = {}
    # if |fool| == k, every state is beta(f); domain of node = compatible fooling members
    dom = {}
    for s in nodes:
        if len(fool) == k:
            dom[s] = [q for q, f in enumerate(fool) if compatible(s, f)]
        else:
            dom[s] = list(range(k))
        if not dom[s]: return False, len(fool), 'empty domain'
        for q in dom[s]: X[s, q] = nv()
        cls.append([X[s, q] for q in dom[s]])
        for a, b in itertools.combinations(dom[s], 2): cls.append([-X[s, a], -X[s, b]])
    for q, f in enumerate(fool):
        cls.append([X[f, q]])  # pure renaming (symmetry breaking)
    Z = {}
    outs = sorted(set(out.values()), key=str)
    for q in range(k):
        for o in outs: Z[q, o] = nv()
        for a, b in itertools.combinations(outs, 2): cls.append([-Z[q, a], -Z[q, b]])
    for s in nodes:
        for q in dom[s]: cls.append([-X[s, q], Z[q, out[s]]])
    Tv = {}
    for s in nodes:
        for c in children.get(s, []):
            y = c[-1]
            for q in dom[s]:
                for q2 in dom[c]:
                    if (q, y, q2) not in Tv: Tv[q, y, q2] = nv()
                # x[s,q] -> OR_{q2 in dom c} (x[c,q2] & t[q,y,q2]) ; encode: x[s,q] & x[c,q2] -> t ; and t[q,y,q2] & x[s,q] -> x[c,q2]
                for q2 in dom[c]:
                    cls.append([-X[s, q], -X[c, q2], Tv[q, y, q2]])
    # functionality of t
    byqy = {}
    for (q, y, q2), v in Tv.items(): byqy.setdefault((q, y), []).append(v)
    for vs in byqy.values():
        for a, b in itertools.combinations(vs, 2): cls.append([-a, -b])
    with Cadical153(bootstrap_with=cls) as S:
        r = S.solve()
    return r, len(fool), len(cls)

if __name__ == '__main__':
    seed, m, reps = int(sys.argv[1]), int(sys.argv[2]), int(sys.argv[3])
    n = int(sys.argv[4]) if len(sys.argv) > 4 else 1
    rnd = random.Random(seed)
    T = list(range(1, m+1))
    N = 2*n; kform = (2**(N+1)-1) + 2**N*(5*m+4) + (5*m+10)
    cases = [ ([(1,2),(2,1)], [(1,2),(2,1)], 1), ([(1,2)], [(1,2)], 1) ] if m == 2 else []
    for _ in range(reps):
        H = [p for p in itertools.product(T, T) if rnd.random() < 0.45]
        Vr = [p for p in itertools.product(T, T) if rnd.random() < 0.45]
        cases.append((H, Vr, rnd.choice(T)))
    agree = 0
    for H, Vr, t0 in cases:
        out = build(T, H, Vr, t0, n)
        til = tileable(T, set(H), set(Vr), t0, n)
        r, f, c = min_le(out, kform)
        r1, _, _ = (None, None, None)
        print('H', H, 'V', Vr, 't0', t0, '|L|', len(out), 'k', kform, 'fool', f, 'tileable', til, 'SAT(min<=k)', r, flush=True)
        agree += (til == r)
    print('agree', agree, '/', len(cases))
