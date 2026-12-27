"""Check of Lemma 4.1 (tableau slot presentation of an NP-circuit-presented hypergraph, with
existential witness bits inside the position).  Built from scratch: random circuits C_s(u_1..u_s,w),
C'_s = C_s AND Distinct_s, positions x = sigma u_1..u_r w g, local automata as explicit DFAs/NFAs,
N_k = union of the local automata.  Checked: A(v,x) = [r] for invalid x and
A(v,x) = [s] minus {i : u_i = v} for valid x (exhaustively over all v and x when r=2; for r=3 over
all valid x, all one-bit corruptions of valid x, and random x), the carried edges are exactly the
edges of H (exists w), and (r=2) tau(P) = chi(H) by brute force on the full answer table."""
import sys, random, itertools
from boxlib import NFA, union_nfa, bits, tau_brute
rng = random.Random(int(sys.argv[1])); r = int(sys.argv[2]); trials = int(sys.argv[3])
n = 2; p = 1
OPS = {'and': lambda a, b: a & b, 'or': lambda a, b: a | b, 'xor': lambda a, b: a ^ b, 'nand': lambda a, b: 1 - (a & b)}

def random_circuit(s):
    """gates over inputs ('in',i), i < s*n+p ; returns list of (op, x, y) operands ('in',i) or ('g',j)."""
    ninp = s * n + p; gates = []
    for j in range(rng.randint(1, 3)):
        ops = [('in', i) for i in range(ninp)] + [('g', jj) for jj in range(j)]
        gates.append((rng.choice(list(OPS)), rng.choice(ops), rng.choice(ops)))
    return gates
def with_distinct(gates, s):
    g = list(gates); out = ('g', len(g) - 1); diffs = []
    for a, b in itertools.combinations(range(s), 2):
        xs = []
        for bb in range(n):
            g.append(('xor', ('in', a * n + bb), ('in', b * n + bb))); xs.append(('g', len(g) - 1))
        g.append(('or', xs[0], xs[1])); diffs.append(('g', len(g) - 1))
    acc = out
    for d in diffs:
        g.append(('and', acc, d)); acc = ('g', len(g) - 1)
    return g
def evalc(gates, inp):
    val = []
    for op, a, b in gates:
        f = lambda o: inp[o[1]] if o[0] == 'in' else val[o[1]]
        val.append(OPS[op](f(a), f(b)))
    return val

for trial in range(trials):
    C = {s: random_circuit(s) for s in range(2, r + 1)}
    Cp = {s: with_distinct(C[s], s) for s in range(2, r + 1)}
    G = max(len(g) for g in Cp.values()); lam = (r + 1 - 1).bit_length() if r + 1 > 1 else 1
    lam = max(1, (r).bit_length())       # ceil(log2(r+1))
    L = lam + r * n + p + G; ell = n
    # layout of v#x : v occupies 0..n-1, '#' at n, x at n+1..
    off_sig = n + 1; off_u = lambda i, b: n + 1 + lam + i * n + b; off_w = n + 1 + lam + r * n
    off_g = lambda j: off_w + p + j; total = n + 1 + L
    def inpos(s, o):   # position (in v#x) of circuit input o of C'_s
        if o[0] == 'g': return off_g(o[1])
        i = o[1]
        return off_u(i // n, i % n) if i < s * n else off_w + (i - s * n)
    def sig_code(s): return tuple((s >> (lam - 1 - i)) & 1 for i in range(lam))
    def local(watch, pred, tag):
        """DFA on strings of length `total` over {0,1,#} (# only at index n) accepting iff pred(bits at watch)."""
        watch = list(watch); trans = {}; fin = set()
        def st(i, rec): return (tag, i, rec)
        frontier = {st(0, ())}
        for i in range(total):
            nxt = set()
            for (_, _, rec) in frontier:
                syms = ['#'] if i == n else [0, 1]
                for a in syms:
                    rec2 = rec + ((a,) if i in watch else ())
                    trans.setdefault((st(i, rec), a), set()).add(st(i + 1, rec2)); nxt.add(st(i + 1, rec2))
            frontier = nxt
        for (_, _, rec) in frontier:
            if pred(dict(zip(watch, rec))): fin.add(st(total, rec))
        return NFA({st(0, ())}, trans, fin)
    sigpos = list(range(off_sig, off_sig + lam))
    autos_common = [local(sigpos, lambda d: tuple(d[q] for q in sigpos) not in [sig_code(s) for s in range(2, r + 1)], 'nocode')]
    for s in range(2, r + 1):
        for j, (op, a, b) in enumerate(Cp[s]):
            wp = sorted(set(sigpos + [off_g(j), inpos(s, a), inpos(s, b)]))
            def pr(d, s=s, j=j, op=op, a=a, b=b):
                return tuple(d[q] for q in sigpos) == sig_code(s) and d[off_g(j)] != OPS[op](d[inpos(s, a)], d[inpos(s, b)])
            autos_common.append(local(wp, pr, ('atom', s, j)))
        jo = len(Cp[s]) - 1
        autos_common.append(local(sorted(set(sigpos + [off_g(jo)])),
                                  lambda d, s=s, jo=jo: tuple(d[q] for q in sigpos) == sig_code(s) and d[off_g(jo)] == 0, ('out', s)))
    N = []
    for k in range(1, r + 1):
        extra = []
        for s in range(max(k, 2), r + 1):
            for b in range(n):
                extra.append(local(sorted(set(sigpos + [b, off_u(k - 1, b)])),
                                   lambda d, s=s, b=b, k=k: tuple(d[q] for q in sigpos) == sig_code(s) and d[b] != d[off_u(k - 1, b)], ('neq', k, s, b)))
        N.append(union_nfa(autos_common + extra))
    # ground truth
    V = list(itertools.product((0, 1), repeat=n))
    def edge_of(s, us):
        return len(set(us)) == s and any(evalc(C[s], [bb for u in us for bb in u] + list(w))[-1] for w in itertools.product((0, 1), repeat=p))
    H = set()
    for s in range(2, r + 1):
        for us in itertools.product(V, repeat=s):
            if edge_of(s, us): H.add(frozenset(us))
    def decode(x):
        sg = x[:lam]; s = int(''.join(map(str, sg)), 2)
        if not (2 <= s <= r): return None
        us = [tuple(x[lam + i * n: lam + (i + 1) * n]) for i in range(r)]
        w = list(x[lam + r * n: lam + r * n + p]); g = list(x[lam + r * n + p:])
        inp = [bb for u in us[:s] for bb in u] + w
        val = evalc(Cp[s], inp)
        if g[:len(val)] != val or val[-1] != 1: return None
        return s, us[:s]
    def expected(v, x):
        d = decode(x)
        if d is None: return frozenset(range(1, r + 1))
        s, us = d
        return frozenset(range(1, s + 1)) - {i + 1 for i in range(s) if us[i] == v}
    def actual(v, x):
        wd = tuple(v) + ('#',) + tuple(x)
        return frozenset(k + 1 for k in range(r) if N[k].accepts(wd))
    if r == 2:
        Xs = list(itertools.product((0, 1), repeat=L))
    else:
        valid = []
        for s in range(2, r + 1):
            for us in itertools.product(V, repeat=r):
                for w in itertools.product((0, 1), repeat=p):
                    val = evalc(Cp[s], [bb for u in us[:s] for bb in u] + list(w))
                    g = val + [0] * (G - len(val))
                    valid.append(tuple(sig_code(s)) + tuple(bb for u in us for bb in u) + tuple(w) + tuple(g))
        Xs = set(valid)
        for x in valid[::3]:
            for i in range(L): Xs.add(x[:i] + (1 - x[i],) + x[i + 1:])
        for _ in range(3000): Xs.add(tuple(rng.randint(0, 1) for _ in range(L)))
        Xs = list(Xs)
    carried = set(); bad = 0
    for x in Xs:
        d = decode(x)
        if d is not None: carried.add(frozenset(d[1]))
        for v in V:
            if actual(v, x) != expected(v, x): bad += 1
    assert bad == 0, ('answer-set mismatch', trial)
    assert carried <= H and (r == 2 and carried == H or r == 3 and carried == H), ('edge mismatch', trial)
    nw = sum(1 for e in H for us in itertools.permutations(sorted(e)) if not any(evalc(C[len(us)], [bb for u in us for bb in u] + [0]*p)[-1:]) and edge_of(len(us), us))
    msg = f'trial {trial}: r={r} L={L} |positions tested|={len(Xs)} |E(H)|={len(H)} (ordered tuples needing w!=0: {nw}) answer sets OK, carried edges = E(H)'
    if r == 2:
        T = {(v, x): actual(v, x) for v in V for x in Xs}
        # chi(H) by brute force
        chi = next(c for c in range(1, 5) if any(all(len({col[V.index(u)] for u in e}) > 1 for e in H) for col in itertools.product(range(c), repeat=4)))
        tau = tau_brute(n, L, T, r); assert tau == chi, ('tau != chi', tau, chi)
        msg += f', tau = chi = {chi}'
    print(msg, flush=True)
print('ALL OK')
