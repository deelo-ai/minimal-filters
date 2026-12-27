"""Theorem 3 check: the union-of-DFAs filter F_U (paper, Construction con:FU, rules U1-U7),
built from scratch with N = one trie DFA, then made tree-shaped (sinks duplicated, the
shared f-chains split by the guard bit).  Checks: every component deterministic, each
component's underlying simple graph is a tree, and min = 5*2^l+1 on YES / > on NO."""
import sys, time
from itertools import product
from filt import Filter, determinize, greedy_clique, sim_exists_fixed
from hard import trie_nfa, dup_sinks
def FU(N, l):
    D = {(p, a): q for (p, a, q) in N['D']}; Fin = N['F']
    E = set(); col = {}
    def v(n, c): col[n] = {c}; return n
    bits = '01'; nb = lambda a: '1' if a == '0' else '0'
    for j in range(l + 1): v(('t', j), 'd%d' % j)
    for j in range(l): v(('w', j), 'e%d' % j)
    for c in (1, 2, 3):
        for j in range(l): v(('r', c, j), 'e%d' % j)
        v(('h', c), 'eta%d' % c)
    for j in range(l):
        for a in bits: E.add((('t', j), a, ('t', j + 1)))
    E.add((('t', l), '#', ('w', 0)))
    for c in (1, 2, 3): E.add((('t', 0), 'n%d' % c, ('r', c, 0)))
    for j in range(l - 1):
        for a in bits:
            E.add((('w', j), a, ('w', j + 1)))
            for c in (1, 2, 3): E.add((('r', c, j), a, ('r', c, j + 1)))
    for c in (1, 2, 3):
        for j in range(l): E.add((('r', c, j), '!', ('h', c)))
    V0 = {('t', 0)}
    for i in range(1, l + 1):
        V0.add(('mu', i, 0))
        for j in range(i): v(('mu', i, j), 'd%d' % j)
        for a in bits:
            for j in range(i, l + 1): v(('m', i, a, j), 'd%d' % j)
            for j in range(i): v(('g', i, a, j), 'e%d' % j)
        for j in range(i, l): v(('f', i, j), 'e%d' % j)
        v(('o', i, 0), 'b0'); v(('o', i, 1), 'b1')
        for j in range(i - 1):
            for a in bits: E.add((('mu', i, j), a, ('mu', i, j + 1)))
        for a in bits:
            E.add((('mu', i, i - 1), a, ('m', i, a, i)))
            for j in range(i, l + 1):
                if j < l:
                    for a2 in bits: E.add((('m', i, a, j), a2, ('m', i, a, j + 1)))
                E.add((('m', i, a, j), 's%d' % i, ('o', i, int(a))))
            E.add((('m', i, a, l), '#', ('g', i, a, 0)))
            for j in range(i - 1):
                for a2 in bits: E.add((('g', i, a, j), a2, ('g', i, a, j + 1)))
            E.add((('g', i, a, i - 1), nb(a), ('f', i, i) if i < l else ('o', i, 0)))
        for j in range(i, l):
            for a2 in bits: E.add((('f', i, j), a2, ('f', i, j + 1) if j + 1 < l else ('o', i, 0)))
        if i <= l - 1:
            for c in (1, 2, 3):
                for j in range(i): v(('muc', i, c, j), 'e%d' % j)
                for a in bits:
                    for j in range(i, l): v(('mc', i, c, a, j), 'e%d' % j)
                E.add((('mu', i, 0), 'n%d' % c, ('muc', i, c, 0)))
                for j in range(i - 1):
                    for a in bits: E.add((('muc', i, c, j), a, ('muc', i, c, j + 1)))
                for a in bits:
                    E.add((('muc', i, c, i - 1), a, ('mc', i, c, a, i)))
                    for j in range(i, l):
                        if j < l - 1:
                            for a2 in bits: E.add((('mc', i, c, a, j), a2, ('mc', i, c, a, j + 1)))
                        E.add((('mc', i, c, a, j), 's%d' % i, ('o', i, int(a))))
    V0.add(('nu', '', 0)); v(('o1N',), 'b1')
    for p in N['Q']:
        if len(p) <= l: v(('nu', p, len(p)), 'd%d' % len(p))
        elif len(p) <= 2 * l: v(('nup', p, len(p) - l - 1), 'e%d' % (len(p) - l - 1))
    for (p, a, q) in N['D']:
        if len(p) < l: E.add((('nu', p, len(p)), a, ('nu', q, len(q))))
        elif len(p) == l: E.add((('nu', p, l), '#', ('nup', q, 0)))
        elif len(q) < 2 * l + 1: E.add((('nup', p, len(p) - l - 1), a, ('nup', q, len(q) - l - 1)))
        elif q in Fin: E.add((('nup', p, l - 1), a, ('o1N',)))
    Y = ['0', '1', '#', '!', 'n1', 'n2', 'n3'] + ['s%d' % i for i in range(1, l + 1)]
    return Filter(list(col), V0, Y, E, col).trim()
def split_f(F):
    """split each shared f-chain by the guard bit through which it is entered"""
    E = set(); col = dict(F.col)
    for (u, z, v) in F.E:
        if u[0] == 'g' and v[0] == 'f':
            E.add((u, z, ('f', v[1], v[2], u[2])))
        elif u[0] == 'f':
            for a in '01':
                v2 = ('f', v[1], v[2], a) if v[0] == 'f' else v
                E.add((('f', u[1], u[2], a), z, v2))
        else:
            E.add((u, z, v))
    for x in list(col):
        if x[0] == 'f':
            for a in '01': col[('f', x[1], x[2], a)] = col[x]
            del col[x]
    return Filter(list(col), F.V0, F.Z, E, col, F.C).trim()
def components(F):
    adj = {v: set() for v in F.V}
    for (u, z, v) in F.E: adj[u].add(v); adj[v].add(u)
    seen = set(); comps = []
    for s in F.V0:
        st = [s]; c = set()
        while st:
            x = st.pop()
            if x in c: continue
            c.add(x); st += list(adj[x])
        comps.append(c)
    return comps, adj
if __name__ == '__main__':
    inst = sys.argv[1]
    if inst == 'l1edge': l, Ec = 1, {('0', '1'), ('1', '0')}
    else:
        l = 2; A = [''.join(p) for p in product('01', repeat=2)]
        if inst == 'l2K4': Ec = {(u, v) for u in A for v in A if u != v}
        else:
            cyc = ['00', '01', '11', '10']; Ec = set()
            for i in range(4): Ec |= {(cyc[i], cyc[(i + 1) % 4]), (cyc[(i + 1) % 4], cyc[i])}
    F = dup_sinks(split_f(FU(trie_nfa(l, Ec), l))); k = 5 * 2 ** l + 1
    comps, adj = components(F)
    assert sum(len(c) for c in comps) == len(F.V) and len(set().union(*comps)) == len(F.V), 'components overlap'
    for c in comps:
        nE = len({frozenset((u, v)) for (u, z, v) in F.E if u in c})
        assert nE == len(c) - 1, 'component is not a tree'
    for u in F.V:
        for z, vs in F.succ[u].items(): assert len(vs) <= 1, 'not deterministic'
    det = determinize(F)
    bitstr = lambda n: [''.join(p) for m in range(n + 1) for p in product('01', repeat=m)]
    K = [list(p) for p in bitstr(l)] + [['n%d' % c] + list(q) for c in (1, 2, 3) for q in bitstr(l - 1)] \
        + [['0', 's1'], ['1', 's1'], ['n1', '!'], ['n2', '!'], ['n3', '!']]
    def reach(w):
        S = F.V0
        for y in w: S = F.post(S, y)
        return S
    cl = greedy_clique(det, [reach(w) for w in K])
    print(inst, 'docks=%d |V|=%d all components deterministic out-trees; |Det|=%d clique=%d k=%d' % (len(F.V0), len(F.V), len(det['states']), len(cl), k))
    for kk in (k - 1, k):
        print('  simulator with %d states: %s' % (kk, sim_exists_fixed(F, kk, det, cl)), flush=True)
