"""The filter F(N, l) of Construction con:F of the paper (pfdm.tex, Sec. 4.3), built from
scratch from the written definition, with N given as an NFA (here: a trie of the finite
language {u#x : (u,x) not in E}, which has the language required by Def. nfaconf).
Also: sink duplication (a harmless normalisation) used before drawing."""
from filt import Filter
from itertools import product


def trie_nfa(l, E):
    """NFA (as dict) accepting {u#x : u,x in {0,1}^l, (u,x) not in E}; states = prefixes."""
    words = [u + '#' + x for u in map(''.join, product('01', repeat=l))
             for x in map(''.join, product('01', repeat=l)) if (u, x) not in E]
    Q = {''}; D = set(); Fin = set()
    for w in words:
        for i in range(len(w)):
            Q.add(w[:i + 1]); D.add((w[:i], w[i], w[:i + 1]))
        Fin.add(w)
    return {'Q': Q, 'I': {''}, 'D': D, 'F': Fin}


def filter_F(N, l):
    Q, I, Dl, Fin = N['Q'], N['I'], N['D'], N['F']
    Delta = {}
    for (p, a, q) in Dl:
        Delta.setdefault((p, a), set()).add(q)
    bits = '01'
    Y = ['0', '1', '#', '!', 'n1', 'n2', 'n3'] + ['s%d' % i for i in range(1, l + 1)]
    col = {}; E = set()
    def V(name, colour):
        col[name] = {colour}
        return name
    for j in range(l + 1):
        V(('t', j), 'd%d' % j)
    for i in range(1, l + 1):
        for a in bits:
            for j in range(i, l + 1):
                V(('m', i, a, j), 'd%d' % j)
    for p in Q:
        for j in range(l + 1):
            V(('nu', p, j), 'd%d' % j)
    for c in (1, 2, 3):
        for j in range(l):
            V(('r', c, j), 'e%d' % j)
        for i in range(1, l):
            for a in bits:
                for j in range(i, l):
                    V(('mc', c, i, a, j), 'e%d' % j)
    for j in range(l):
        V(('w', j), 'e%d' % j)
    for i in range(1, l + 1):
        for a in bits:
            for j in range(i):
                V(('g', i, a, j), 'e%d' % j)
    for j in range(1, l):
        V(('f', j), 'e%d' % j)
    for p in Q:
        for j in range(l):
            V(('nup', p, j), 'e%d' % j)
    V(('o', 0), 'b0'); V(('o', 1), 'b1')
    for c in (1, 2, 3):
        V(('h', c), 'eta%d' % c)
    V0 = {('t', 0)} | {('nu', p, 0) for p in I}
    for j in range(l):                                          # T1
        for a in bits:
            E.add((('t', j), a, ('t', j + 1))); E.add((('t', j), a, ('m', j + 1, a, j + 1)))
    E.add((('t', l), '#', ('w', 0)))                             # T2
    for c in (1, 2, 3):
        E.add((('t', 0), 'n%d' % c, ('r', c, 0)))                # T3
    for i in range(1, l + 1):                                    # T4, T6
        for a in bits:
            for j in range(i, l + 1):
                if j < l:
                    for a2 in bits:
                        E.add((('m', i, a, j), a2, ('m', i, a, j + 1)))
                E.add((('m', i, a, j), 's%d' % i, ('o', int(a))))
            E.add((('m', i, a, l), '#', ('g', i, a, 0)))
    for p in Q:                                                  # T5, T6, T13
        for j in range(l):
            for a in bits:
                for q in Delta.get((p, a), ()):
                    E.add((('nu', p, j), a, ('nu', q, j + 1)))
        for q in Delta.get((p, '#'), ()):
            E.add((('nu', p, l), '#', ('nup', q, 0)))
        for j in range(l):
            for a in bits:
                for q in Delta.get((p, a), ()):
                    if j + 1 < l:
                        E.add((('nup', p, j), a, ('nup', q, j + 1)))
                    elif q in Fin:
                        E.add((('nup', p, l - 1), a, ('o', 1)))
    for c in (1, 2, 3):                                          # T7, T8, T10
        for j in range(l):
            if j < l - 1:
                for a in bits:
                    E.add((('r', c, j), a, ('r', c, j + 1))); E.add((('r', c, j), a, ('mc', c, j + 1, a, j + 1)))
            E.add((('r', c, j), '!', ('h', c)))
        for i in range(1, l):
            for a in bits:
                for j in range(i, l):
                    if j < l - 1:
                        for a2 in bits:
                            E.add((('mc', c, i, a, j), a2, ('mc', c, i, a, j + 1)))
                    E.add((('mc', c, i, a, j), 's%d' % i, ('o', int(a))))
    for j in range(l - 1):                                       # T9
        for a in bits:
            E.add((('w', j), a, ('w', j + 1)))
    for i in range(1, l + 1):                                    # T11
        for a in bits:
            for j in range(i):
                if j + 1 < i:
                    for a2 in bits:
                        E.add((('g', i, a, j), a2, ('g', i, a, j + 1)))
                else:
                    na = '1' if a == '0' else '0'
                    E.add((('g', i, a, i - 1), na, ('f', i) if i < l else ('o', 0)))
    for j in range(1, l):                                        # T12
        for a in bits:
            E.add((('f', j), a, ('f', j + 1) if j + 1 < l else ('o', 0)))
    Vs = list(col)
    return Filter(Vs, V0, Y, E, col).trim(), 5 * 2 ** l + 1


def dup_sinks(F):
    """replace every transition into a sink (vertex without out-transitions) by a
    transition into a private copy of the sink; same language, same outputs."""
    sinks = {v for v in F.V if not any(F.succ[v].values())}
    E = set(); col = {}
    for v in F.V:
        if v not in sinks:
            col[v] = F.col[v]
    for (u, z, v) in F.E:
        if v in sinks:
            cp = ('copy', v, u, z); col[cp] = F.col[v]; E.add((u, z, cp))
        else:
            E.add((u, z, v))
    for v in F.V0 & sinks:
        col[v] = F.col[v]
    return Filter(list(col), F.V0, F.Z, E, col, F.C)
