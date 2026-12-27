"""Theorem Q' (compact index family Y_n, found by refuter #2; re-verified here with this round's own code).
|V| = 4n+3.  Letters z_{k,b}, y_k, '#', s_{k1,b1,k2,1-b1} (k1 != k2).
init: loops on all z, and z_{k,b} also -> (k,b); (k,b) loops on z_{k2,.} for k2 != k;
(k,b) -#-> ACC; (k,b) -y_k-> (k,b)'; (k,b)' -#-> REJ; s_{k1,b1,k2,b2}: (k1,b1)' -> ACC, (k2,b2)' -> REJ.
Checks: disjointness, kappa (SAT colouring), no n-state separator (SAT), and the explicit (n+1)-state DFA
(q accepting; p_k rejecting) separates (exact product check).   usage: python3 compactfam.py NMAX"""
import sys, time
from cellcover import *

def build(n):
    st, let, tr = {}, {}, {}
    S = lambda x: st.setdefault(x, len(st)); L = lambda x: let.setdefault(x, len(let))
    def add(u, a, v): tr.setdefault((S(u), L(a)), set()).add(S(v))
    S('init')
    for k in range(n):
        for b in (0, 1):
            add('init', ('z', k, b), 'init'); add('init', ('z', k, b), (k, b))
            for k2 in range(n):
                if k2 != k:
                    for b2 in (0, 1): add((k, b), ('z', k2, b2), (k, b))
            add((k, b), '#', 'ACC'); add((k, b), ('y', k), ('P', k, b)); add(('P', k, b), '#', 'REJ')
    for k1 in range(n):
        for k2 in range(n):
            if k1 != k2:
                for b1 in (0, 1):
                    a = ('s', k1, b1, k2, 1 - b1)
                    add(('P', k1, b1), a, 'ACC'); add(('P', k2, 1 - b1), a, 'REJ')
    return Inst(len(st), len(let), tr, {S('init')}, {S('ACC')}, {S('REJ')}), st, let

def explicit_dfa_ok(inst, let, n):
    # states: 0 = q (accepting), 1+k = p_k (rejecting)
    inv = {v: k for k, v in let.items()}
    def delta(s, a):
        x = inv[a]
        if s == 0:
            return 1 + x[1] if x[0] == 'y' else 0
        k = s - 1
        if x[0] == 's' and x[1] == k: return 0
        return s
    seen = {(0, inst.I)}; stack = [(0, inst.I)]
    while stack:
        s, C = stack.pop()
        if (C & inst.F1) and s != 0: return False
        if (C & inst.F0) and s == 0: return False
        for a in range(inst.s):
            D = inst.step(C, a)
            if D and (delta(s, a), D) not in seen:
                seen.add((delta(s, a), D)); stack.append((delta(s, a), D))
    return True

if __name__ == '__main__':
    for n in range(2, int(sys.argv[1]) + 1):
        t = time.time()
        inst, st, let = build(n)
        assert inst.languages_disjoint()
        C = inst.cells(); B = inst.bad()
        cells, E = conflict_graph(C, B)
        kap = chromatic(len(cells), E)
        no_n = not sep_dfa_exists(inst, n)
        ok = explicit_dfa_ok(inst, let, n)
        print(f"n={n} |V|={inst.n} letters={inst.s} cells={len(cells)} kappa={kap} "
              f"no_{n}_state_sep={no_n} explicit_{n+1}_state_DFA_separates={ok} t={time.time()-t:.1f}s", flush=True)
