"""Theorem Q family (closure vs cut).  Explicit words over alphabet
   x_1..x_N, y_1..y_N, t_{ij} (i<j), #.
   P = { x_i y_j t_ij : i<j }  u  { x_i # : all i }
   N = { x_j y_i t_ij : i<j }  u  { x_i y_j # : all i,j }
Built as a trie (a DFA), so cells are singletons.
usage: python3 swapfam.py NMAX"""
import sys, math
from cellcover import *

def build(N):
    letters = {}
    def L(name):
        if name not in letters: letters[name] = len(letters)
        return letters[name]
    P, Nw = [], []
    for i in range(N):
        for j in range(N):
            if i < j:
                P.append((('x', i), ('y', j), ('t', i, j)))
                Nw.append((('x', j), ('y', i), ('t', i, j)))
        P.append((('x', i), ('#',)))
        for j in range(N):
            Nw.append((('x', i), ('y', j), ('#',)))
    # trie
    trans = {}; node = {(): 0}; F1 = set(); F0 = set()
    def ins(w, fin):
        cur = ()
        for c in w:
            a = L(c)
            nxt = cur + (c,)
            if nxt not in node:
                node[nxt] = len(node)
                trans.setdefault((node[cur], a), set()).add(node[nxt])
            cur = nxt
        fin.add(node[cur])
    for w in P: ins(w, F1)
    for w in Nw: ins(w, F0)
    return Inst(len(node), len(letters), trans, {0}, F1, F0), len(P) + len(Nw)

if __name__ == '__main__':
    for N in range(2, int(sys.argv[1]) + 1):
        inst, nw = build(N)
        assert inst.languages_disjoint()
        C = inst.cells(); B = inst.bad()
        cells, E = conflict_graph(C, B)
        kap = chromatic(len(cells), E)
        ms = minsep(inst, lo=kap)
        print(f"N={N} |Q|={inst.n} words={nw} letters={inst.s} cells={len(cells)} kappa={kap} "
              f"minsep={ms} lower(2sqrtN)={2*math.sqrt(N):.2f} ceil-bound={min(t + math.ceil(N/t) for t in range(1,N+1))}", flush=True)
