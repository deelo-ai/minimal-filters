import sys, json
import os
sys.path[:0] = ['.', os.path.join(os.path.dirname(os.path.abspath(__file__)), '..')]
import minsat, export
J = export.export(json.loads(sys.argv[1]))
n, Y, V0, succ, col = minsat.load(J)
minsat.YIDX = {y: i for i, y in enumerate(Y)}
L, d, W = minsat.beliefs(n, Y, V0, succ)
# conservative alarm: deterministic input = belief DFA; colour alarm iff restricted colour possible
cs = [frozenset(c for v in S for c in col[v]) for S in L]
allc = sorted(set().union(*cs)); print("colours", allc)
flag = [c for c in allc if 'in' in c.lower() and 'not' not in c.lower()] or [allc[-1]]
print("flag", flag)
C = [frozenset(['alarm']) if (set(flag) & c) else frozenset(['ok']) for c in cs]
# treat the DFA as the filter: "beliefs" of DFA are singleton states => reuse L,d directly
bad = minsat.incompat(L, d, C)
cl = minsat.greedy_clique(len(L), bad, 300)
print(json.dumps({"reach": len(L), "alarm_states": sum(c == frozenset(['alarm']) for c in C), "clique_lb": len(cl)}), flush=True)
if len(sys.argv) > 2:
    minsat.WORD = W
    for k in map(int, sys.argv[2].split(',')):
        r, t, D = minsat.solve_k(L, d, C, ['alarm', 'ok'], k, cl, float(sys.argv[3]))
        print(k, r, t, D and minsat.verify(L, d, C, D), flush=True)
