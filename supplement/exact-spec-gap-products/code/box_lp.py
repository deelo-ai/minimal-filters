"""Check Lemma X (box characterisation): for random acyclic NFAs N+ , N- with disjoint languages,
chi_f(Dist A) computed directly (LP over maximal independent sets of the prefix graph) equals the
'box LP' whose columns are pairs (U+,U-) of NFA-state sets with (U+ x U-) cap R = empty and whose rows are
realised types (S+(x), S-(x)).  usage: box_lp.py SEED N"""
import sys, random, itertools
import numpy as np
from scipy.optimize import linprog
from sep import chi_frac

def rand_nfa(rng, L, ns, density):
    # layered NFA: layer t has ns states; start set at layer 0; finals at layer L
    tr = {}
    for t in range(L):
        for q in range(ns):
            for a in (0, 1):
                tr[(t, q), a] = [(t + 1, r) for r in range(ns) if rng.random() < density]
    starts = [(0, q) for q in range(ns) if rng.random() < 0.6] or [(0, 0)]
    fins = [(L, q) for q in range(ns) if rng.random() < 0.5] or [(L, 0)]
    return tr, starts, fins

def lang(nfa, L):
    tr, st, fi = nfa
    out = set()
    for w in itertools.product((0, 1), repeat=L):
        S = set(st)
        for a in w: S = {r for q in S for r in tr[q, a]}
        if S & set(fi): out.add(w)
    return out

def subset(nfa, x):
    tr, st, fi = nfa
    S = set(st)
    for a in x: S = {r for q in S for r in tr[q, a]}
    return frozenset(S)

def suffix_lang(nfa, q, L):
    tr, st, fi = nfa
    t = q[0]
    out = set()
    for z in itertools.product((0, 1), repeat=L - t):
        S = {q}
        for a in z: S = {r for p in S for r in tr[p, a]}
        if S & set(fi): out.add(z)
    return out

seed, N = int(sys.argv[1]), int(sys.argv[2])
rng = random.Random(seed)
done = 0; bad = 0
while done < N:
    L = rng.choice([2, 3, 4, 5]); ns = rng.choice([2, 3, 4])
    Np = rand_nfa(rng, L, ns, 0.45); Nn = rand_nfa(rng, L, ns, 0.45)
    P = lang(Np, L); Q = lang(Nn, L)
    if not P or not Q or (P & Q): continue
    words = P | Q
    prefixes = sorted({w[:t] for w in words for t in range(L + 1)})
    if len(prefixes) > 30: continue
    done += 1
    lab = {w: True for w in P}; lab.update({w: False for w in Q})
    # direct Dist
    def dist(x, y):
        t = len(x)
        if len(y) != t: return False   # layered: different lengths never share a labelled completion
        for z in itertools.product((0, 1), repeat=L - t):
            a, b = lab.get(x + z), lab.get(y + z)
            if a is not None and b is not None and a != b: return True
        return False
    V = list(range(len(prefixes)))
    E = [(i, j) for i in V for j in V if i < j and dist(prefixes[i], prefixes[j])]
    direct = chi_frac(V, E)
    # box LP. states of the two NFAs, R relation
    Sp = sorted({q for q in [(t, s) for t in range(L + 1) for s in range(ns)]})
    R = set()
    for q in Sp:
        for q2 in Sp:
            if q[0] == q2[0] and suffix_lang(Np, q, L) & suffix_lang(Nn, q2, L): R.add((q, q2))
    types = sorted({(subset(Np, x), subset(Nn, x)) for x in prefixes}, key=str)
    # Dist has no edges between different layers, so chi_f = max over layers; the box LP is solved per layer
    box = 0.0
    for t in range(L + 1):
        tt = [ty for ty in types if all(q[0] == t for q in ty[0] | ty[1])]
        tt = [ty for ty in types if (ty[0] | ty[1]) and next(iter(ty[0] | ty[1]))[0] == t]
        if not tt: continue
        lp = [(t, s) for s in range(ns)]
        cols = []
        for mp in range(1 << ns):
            Up = {lp[i] for i in range(ns) if mp >> i & 1}
            for mn in range(1 << ns):
                Un = {lp[i] for i in range(ns) if mn >> i & 1}
                if any((a, b) in R for a in Up for b in Un): continue
                cols.append((Up, Un))
        Aub = np.zeros((len(tt), len(cols)))
        for jj, (Up, Un) in enumerate(cols):
            for ii, (tp, tn) in enumerate(tt):
                if tp <= Up and tn <= Un: Aub[ii, jj] = -1
        r = linprog(np.ones(len(cols)), A_ub=Aub, b_ub=-np.ones(len(tt)), bounds=(0, None), method='highs')
        box = max(box, r.fun)
    box = max(box, 1.0)
    if abs(box - direct) > 1e-6: bad += 1; print('MISMATCH', direct, box, flush=True)
    print('inst', done, 'L', L, 'ns', ns, '|P|', len(P), '|N|', len(Q), 'prefixes', len(prefixes), 'types', len(types), 'chi_f direct %.4f box %.4f' % (direct, box), flush=True)
print('box_lp seed', seed, 'N', N, 'mismatches', bad)
