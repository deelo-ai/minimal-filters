"""Explicit DFA for the perfect-shuffle disjunctive power D_k(A5) (k = 2t components, blocks of 2),
built from an 8-colouring of C5 * C5 (co-normal square).  Counts its states and verifies it
(exhaustively for k=2, on random labelled words for larger k).  State count is
O(k * 8^{k/2}) = o(3^k) = o(sep(A5)^k), refuting exact multiplicativity asymptotically.
usage: block_dfa.py k nrandom seed"""
import itertools, random, sys
from pysat.solvers import Cadical153
from graph_inst import gsample, cycle
from sep import disj_product

n = 5; E5 = cycle(5); NV = 5; NE = 5; SIG = 10
adj = set(E5) | {(v, u) for u, v in E5}
# 8-colouring of the co-normal square
V2 = list(itertools.product(range(5), repeat=2))
var = lambda i, c: i * 8 + c + 1
cls = [[var(i, c) for c in range(8)] for i in range(25)]
for i, a in enumerate(V2):
    for j, b in enumerate(V2):
        if i < j and ((a[0], b[0]) in adj or (a[1], b[1]) in adj):
            for c in range(8): cls.append([-var(i, c), -var(j, c)])
S = Cadical153(bootstrap_with=cls); assert S.solve(); m = set(S.get_model())
col2 = {a: [c for c in range(8) if var(i, c) in m][0] for i, a in enumerate(V2)}
cls_members = {c: [a for a in V2 if col2[a] == c] for c in range(8)}
# 3-colouring of C5 for half-blocks
col1 = {0: 0, 1: 1, 2: 0, 3: 1, 4: 2}
A = gsample(5, E5)
def lab(u, e):  # label of (u, e) in A5 or None
    return A.get((u, e))
def endpoint_in(members_coord, e):
    """unique vertex of the independent set members_coord lying on edge e (letter e>=5), or None"""
    u, v = E5[e - NV]
    hits = [x for x in members_coord if x in (u, v)]
    assert len(hits) <= 1
    return hits[0] if hits else None

k = int(sys.argv[1]); assert k % 2 == 0
nr, seed = int(sys.argv[2]), int(sys.argv[3])
# state = (phase, pos, data). phase 0: round1, pos letters read; data = (block colours tuple, pending vertex)
# phase 1: round2, data = (bits tuple, remaining block colours, pending class for odd pos)
# phase 2: final accept/reject.
def as_vertex(a): return a if a < NV else 0
def step(state, letter):
    ph, pos, data = state
    j = pos  # component index of this letter (perfect shuffle: letter j*SIG + a)
    comp, a = divmod(letter, SIG) if letter < k * SIG else (None, letter - k * SIG)
    if ph == 0:
        cols, pend = data
        u = as_vertex(a)
        if pos % 2 == 0:
            ns = (0, pos + 1, (cols, u))
        else:
            ns = (0, pos + 1, (cols + (col2[(pend, u)],), None))
        if pos + 1 == k: ns = (1, 0, ((), ns[2][0], None))
        return ns
    if ph == 1:
        bits, cols, pend = data
        e = a if NV <= a < NV + NE else NV
        if pos % 2 == 0:
            members = cls_members[cols[0]]
            u = endpoint_in({x[0] for x in members}, e)
            b = lab(u, e) if u is not None else False
            ns = (1, pos + 1, (bits + (bool(b),), cols, cols[0]))
        else:
            members = cls_members[pend]
            u = endpoint_in({x[1] for x in members}, e)
            b = lab(u, e) if u is not None else False
            ns = (1, pos + 1, (bits + (bool(b),), cols[1:], None))
        if pos + 1 == k: ns = (2, 0, (ns[2][0],))
        return ns
    if ph == 2:
        i = a
        return (3, 0, (data[0][i],))
    return state

def run(word):
    st = (0, 0, ((), None))
    for letter in word: st = step(st, letter)
    return st

def count_states():
    # enumerate reachable states by BFS over the layered structure (valid alphabet at each layer)
    from collections import deque
    start = (0, 0, ((), None)); seen = {start}; dq = deque([start])
    while dq:
        s = dq.popleft()
        if s[0] == 3: continue
        if s[0] == 2: letters = [k * SIG + i for i in range(k)]
        else: letters = [s[1] * SIG + a for a in range(SIG)]
        for l in letters:
            t = step(s, l)
            if t not in seen: seen.add(t); dq.append(t)
    return len({s for s in seen if s[0] != 3}) + len({s for s in seen if s[0] == 3})

def accept(word): return run(word)[2][0]

rng = random.Random(seed)
bad = 0; checked = 0
if k == 2:
    P = disj_product(A, 2, sigma=SIG)
    for w, b in P.items():
        checked += 1
        if accept(w) != b: bad += 1
else:
    Alist = list(A.items())
    for _ in range(nr):
        i = rng.randrange(k); (x, b) = rng.choice(Alist)
        xs = [(rng.randrange(SIG), rng.randrange(SIG)) for _ in range(k)]
        if rng.random() < 0.7:  # make others valid-looking too
            xs = [rng.choice(Alist)[0] for _ in range(k)]
        xs[i] = x
        w = [j * SIG + xs[j][0] for j in range(k)] + [j * SIG + xs[j][1] for j in range(k)] + [k * SIG + i]
        checked += 1
        if accept(tuple(w)) != b: bad += 1
nst = count_states()
print('k', k, 'states (layered, final 2 merged as acc/rej values)', nst, '3^k', 3 ** k, '8^(k/2)', 8 ** (k // 2), 'checked', checked, 'bad', bad)
