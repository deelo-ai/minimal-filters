"""Binary-alphabet ETH gadget for fixed k (Theorem C), written from scratch.

fk_ternary(n, edges, acyclic): filter over {a,b,c}, |V| = 4n-1 (cyclic) or 5n-1 (acyclic),
  min = 1 iff G is NOT 3-colourable  (the 3-colouring/universality idea of Fernau-Krebs 2017).
binarize(F, default): generic fixed-length binary encoding with per-vertex default action,
  mid-code nodes coloured with all colours.
pad_letter(F, letter, colour): new initial vertex with fresh colour, entering V0 on an
  EXISTING letter; min increases by exactly one.
"""
import itertools, math, os, sys
sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), '..'))
import pfdm

SIG = ['a', 'b', 'c']


def fk_ternary(n, edges, acyclic=False):
    V, tr, col = [], {}, {}
    def add(v, c):
        V.append(v); col[v] = set(c)
    for i in range(1, n + 1):
        add(('q', i), {'g'})
    add('s', {'b'})
    for x in SIG:
        for d in range(1, n):
            add((x, d), {'g'})
    if acyclic:
        for t in range(1, n + 1):
            add(('phi', t), {'g'})
        fin = ('phi', 1)
    else:
        add('f', {'g'})
        fin = 'f'
    def T(u, y, w):
        tr.setdefault((u, y), set()).add(w)
    for i in range(1, n + 1):
        for y in SIG:
            T(('q', i), y, ('q', i + 1) if i < n else 's')
    for (i, j) in edges:
        i, j = min(i, j), max(i, j)
        for x in SIG:
            T(('q', i), x, (x, j - i))
    for x in SIG:
        for d in range(2, n):
            for y in SIG:
                T((x, d), y, (x, d - 1))
        if n >= 2:
            T((x, 1), x, fin)
    if acyclic:
        for t in range(1, n):
            for y in SIG:
                T(('phi', t), y, ('phi', t + 1))
    else:
        for y in SIG:
            T('f', y, 'f')
    return pfdm.mk(V, {('q', 1)}, SIG, tr, col)


def binarize(F):
    """Fixed-length binary code of the letters (index in F['Y']); default action per vertex is
    'loop' if v loops on a majority of letters with exactly {v}, else 'die'.  Trie nodes for codes
    of non-default letters, a private skip chain for 'loop' defaults.  Internal nodes get all
    colours.  Returns (Fbin, L, defaults)."""
    Y = F['Y']
    L = max(1, math.ceil(math.log2(len(Y))))
    code = {y: format(i, '0%db' % L) for i, y in enumerate(Y)}
    allc = set(F['C'])
    V, tr, col = [], {}, {}
    dflt = {}
    for v in F['V']:
        loops = sum(1 for y in Y if F['tr'].get((v, y), set()) == {v})
        dies = sum(1 for y in Y if not F['tr'].get((v, y)))
        dflt[v] = 'loop' if loops > dies else 'die'
    def B(v):
        return ('B', v)
    for v in F['V']:
        V.append(B(v)); col[B(v)] = set(F['col'][v])
    def T(u, b, w):
        tr.setdefault((u, b), set()).add(w)
    for v in F['V']:
        nd = []
        for y in Y:
            S = F['tr'].get((v, y), set())
            is_def = (S == {v}) if dflt[v] == 'loop' else (not S)
            if not is_def:
                nd.append(y)
        prefixes = set()
        for y in nd:
            for d in range(1, L):
                prefixes.add(code[y][:d])
        node = lambda p: B(v) if p == '' else ('T', v, p)
        for p in sorted(prefixes):
            V.append(node(p)); col[node(p)] = set(allc)
        if dflt[v] == 'loop':
            for m in range(1, L):
                V.append(('S', v, m)); col[('S', v, m)] = set(allc)
                for b in '01':
                    T(('S', v, m), b, ('S', v, m - 1) if m > 1 else B(v))
        ndc = {code[y]: y for y in nd}
        for p in [''] + sorted(prefixes):
            for b in '01':
                q = p + b
                if len(q) == L and q in ndc:
                    for w in F['tr'].get((v, ndc[q]), set()):
                        T(node(p), b, B(w))
                elif len(q) < L and q in prefixes:
                    T(node(p), b, node(q))
                else:  # off-trie (or a default letter at full length)
                    if dflt[v] == 'loop':
                        rem = L - len(q)
                        T(node(p), b, ('S', v, rem) if rem >= 1 else B(v))
    V0 = {B(v) for v in F['V0']}
    return pfdm.mk(V, V0, ['0', '1'], tr, col), L, dflt


def pad_letter(F, letter, colour, name):
    V = [name] + F['V']
    tr = {k: set(s) for k, s in F['tr'].items()}
    tr[(name, letter)] = set(F['V0'])
    col = dict(F['col']); col[name] = {colour}
    return pfdm.mk(V, {name}, F['Y'], tr, col)


def three_colourable(n, edges):
    for cs in itertools.product(range(3), repeat=n):
        if all(cs[i - 1] != cs[j - 1] for (i, j) in edges):
            return True
    return False


def min_is_one(F):
    st, i0, succ, cols = pfdm.det(F)
    inter = set(F['C'])
    for c in cols:
        inter &= c
    return bool(inter)
