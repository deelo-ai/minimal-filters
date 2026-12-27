"""Graph-colouring separation samples and their products.
G-sample: letters 0..n-1 = vertices, letters n.. = edges. For edge e=(u,v), u<v:
   word (u, n+e) positive, (v, n+e) negative.
"""
import sys, itertools, time
from sep import *


def cycle(n):
    return [(i, (i + 1) % n) for i in range(n)]


def gsample(nv, edges):
    s = {}
    for j, (u, v) in enumerate(edges):
        s[(u, nv + j)] = True
        s[(v, nv + j)] = False
    return s

if __name__ == '__main__':
    which = sys.argv[1]
    graphs = {'C5': (5, cycle(5)), 'C3': (3, cycle(3)), 'K2': (2, [(0, 1)]), 'C7': (7, cycle(7)),
              'K4': (4, [(i, j) for i in range(4) for j in range(i + 1, 4)])}
    out = []
    for g1, g2 in [tuple(p.split('x')) for p in which.split(',')]:
        A = gsample(*graphs[g1]); B = gsample(*graphs[g2])
        sA, sB = min_sep(A), min_sep(B)
        for kind in sys.argv[2].split(','):
            t = time.time()
            if kind.startswith('shuffle'): P = shuffle_product(A, B, kind.split('-')[1])
            elif kind.startswith('sync'): P = sync_product(A, B, kind.split('-')[1])
            elif kind.startswith('seq'): P = seq_product(A, B, kind.split('-')[1])
            k = min_sep(P, verbose=False)
            print(g1, g2, kind, 'sep(A)=', sA, 'sep(B)=', sB, 'sep(prod)=', k, '|sample|=', len(P), '%.1fs' % (time.time() - t), flush=True)
