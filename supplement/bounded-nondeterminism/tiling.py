"""Brute-force tiling of the 2^n x 2^n grid with origin tile t0 (backtracking)."""
def tilings(n, T, t0, Rh, Rv, first=True):
    W = 2 ** n
    grid = {}
    cells = [(x, y) for y in range(W) for x in range(W)]
    res = []
    def rec(i):
        if i == len(cells):
            res.append(dict(grid)); return first
        x, y = cells[i]
        for a in ([t0] if (x, y) == (0, 0) else T):
            if x > 0 and (grid[(x - 1, y)], a) not in Rh: continue
            if y > 0 and (grid[(x, y - 1)], a) not in Rv: continue
            grid[(x, y)] = a
            if rec(i + 1): return True
            del grid[(x, y)]
        return False
    rec(0)
    return res

def yes_simulator(inst, t):
    """the k0-state simulator F'_t of Lemma 3.5 (YES direction); t: cell -> tile."""
    import itertools
    from blockfilter import word_bit
    S, B, b = inst.S, inst.B, inst.b
    words = [()]
    for d in range(1, B + 1):
        words += list(itertools.product(S, repeat=d))
    idx = {('n', w): i for i, w in enumerate(words)}
    for c in inst.T: idx[('A', c)] = len(idx)
    for z in ('bot', 'z0', 'z1'): idx[(z,)] = len(idx)
    col = {}
    for w in words: col[idx[('n', w)]] = 'I'
    for c in inst.T: col[idx[('A', c)]] = 'TILE'
    col[idx[('bot',)]] = 'BAD'; col[idx[('z0',)]] = 'B0'; col[idx[('z1',)]] = 'B1'
    delta = {}
    for st, q in idx.items():
        for y in inst.Y():
            delta[(q, y)] = idx[('bot',)]
    for w in words:
        q = idx[('n', w)]
        if len(w) < B:
            for s in S: delta[(q, ('s', s))] = idx[('n', w + (s,))]
        for i in range(1, inst.nq + 1):
            delta[(q, ('?', i))] = idx[(('z1',) if word_bit(w, i, b) else ('z0',))] if i <= b * len(w) else idx[('bot',)]
        if len(w) == B:
            delta[(q, ('#',))] = idx[('A', t[inst.cell(w)])]
    e = idx[('n', ())]
    for c in inst.T:
        delta[(e, ('pi', c))] = idx[('A', c)]
        delta[(idx[('A', c)], ('t', c))] = e
    delta[(e, ('h',))] = e; delta[(e, ('v',))] = e
    return delta, col, e, len(idx)
