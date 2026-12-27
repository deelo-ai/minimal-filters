"""Theorem Q (index family): kappa = 3 but minsep in [n+1, n+3].
Alphabet: bits 0,1; index letters y_1..y_n; '#'; sigma_{k1,b1,k2,b2} (k1 != k2, b1 != b2).
NFA: reading i in {0,1}^n the cell becomes {(k, i_k) : k}; y_k keeps only (k, i_k)'.
  depth-1 (k,b) --#--> F1 ;  depth-2 (k,b)' --#--> F0
  depth-2 (k1,b1)' --sigma_{k1,b1,k2,b2}--> F1 ;  (k2,b2)' --sigma_{k1,b1,k2,b2}--> F0
usage: python3 indexfam.py NMAX"""
import sys
from cellcover import *

def build(n):
    st = {}
    def S(name):
        if name not in st: st[name] = len(st)
        return st[name]
    letters = {}
    def L(name):
        if name not in letters: letters[name] = len(letters)
        return letters[name]
    trans = {}
    def add(u, a, v): trans.setdefault((S(u), L(a)), set()).add(S(v))
    init = S(('w', 0, -1, None))           # before guessing: track position p, guessed k = -1
    # layered: state ('g', k, p, b): k guessed, p letters read, b = recorded bit (None before p>k)
    for k in range(n):
        for p in range(n):
            for b in ([None] if p <= k else [0, 1]):
                src = ('g', k, p, b) if p > 0 else ('w', 0, -1, None)
                for bit in (0, 1):
                    nb = bit if p == k else b
                    dst = ('g', k, p + 1, nb)
                    add(src, ('bit', bit), dst)
    F1, F0 = set(), set()
    acc, rej = S('ACC'), S('REJ')
    F1.add(acc); F0.add(rej)
    for k in range(n):
        for b in (0, 1):
            d1 = ('g', k, n, b)
            add(d1, '#', 'ACC')
            add(d1, ('y', k), ('d2', k, b))
            add(('d2', k, b), '#', 'REJ')
    for k1 in range(n):
        for k2 in range(n):
            if k1 == k2: continue
            for b1 in (0, 1):
                for b2 in (1 - b1,):
                    a = ('sig', k1, b1, k2, b2)
                    add(('d2', k1, b1), a, 'ACC')
                    add(('d2', k2, b2), a, 'REJ')
    return Inst(len(st), len(letters), trans, {init}, F1, F0)

if __name__ == '__main__':
    for n in range(2, int(sys.argv[1]) + 1):
        inst = build(n)
        assert inst.languages_disjoint()
        C = inst.cells(); B = inst.bad()
        cells, E = conflict_graph(C, B)
        kap = chromatic(len(cells), E)
        ms = minsep(inst, lo=kap)
        print(f"n={n} |V|={inst.n} letters={inst.s} cells={len(cells)} kappa={kap} minsep={ms} "
              f"(theory: kappa=3, n+1 <= minsep <= n+3)", flush=True)
