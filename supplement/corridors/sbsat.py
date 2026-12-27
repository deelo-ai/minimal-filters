"""Exact PFDM-DEC by SAT with BFS-based symmetry breaking (Ulyantsev-Zakirzyanov-Shalyto style),
written from scratch.  decide_sb(trans, init, col, k): is there a deterministic simulator
with exactly k states all reachable (equivalently, <= k states; see statecx.md, Remark on padding)."""
import sys, time
from pysat.solvers import Solver
from pysat.card import CardEnc
from core import reach, colours, check_sim

def decide_sb(trans, init, col, k, budget=None):
    states, edges = reach(trans, init)
    m = len(trans); N = len(states)
    C = [colours(col, S) for S in states]
    ncol = max(c.bit_length() for c in col)
    cnt = [0]
    def nv():
        cnt[0] += 1; return cnt[0]
    r = [[nv() for q in range(k)] for i in range(N)]
    t = [[[nv() for q2 in range(k)] for y in range(m)] for q in range(k)]
    o = [[nv() for c in range(ncol)] for q in range(k)]
    cl = [[r[0][0]]]
    for q in range(k):
        for y in range(m):
            cl.append([t[q][y][q2] for q2 in range(k)])
            for a in range(k):
                for b in range(a+1, k):
                    cl.append([-t[q][y][a], -t[q][y][b]])
        cl.append([o[q][c] for c in range(ncol)])
    for (i, y, j) in edges:
        for q in range(k):
            for q2 in range(k):
                cl.append([-r[i][q], -t[q][y][q2], r[j][q2]])
    for i in range(N):
        for q in range(k):
            for c in range(ncol):
                if not (C[i] >> c) & 1:
                    cl.append([-r[i][q], -o[q][c]])
    # BFS symmetry breaking
    e = {}
    for i in range(k):
        for j in range(i+1, k):
            e[i, j] = nv()
            # e <-> OR_y t[i][y][j]
            cl.append([-e[i, j]] + [t[i][y][j] for y in range(m)])
            for y in range(m):
                cl.append([e[i, j], -t[i][y][j]])
    p = {}
    for j in range(1, k):
        for i in range(j):
            p[j, i] = nv()
            # p[j,i] <-> e[i,j] & AND_{i'<i} -e[i',j]
            cl.append([-p[j, i], e[i, j]])
            for i2 in range(i):
                cl.append([-p[j, i], -e[i2, j]])
            cl.append([p[j, i], -e[i, j]] + [e[i2, j] for i2 in range(i)])
        cl.append([p[j, i] for i in range(j)])  # every state j>=1 has a parent < j
    for j in range(1, k-1):
        for i in range(j):
            for i2 in range(i):
                # p[j,i] -> -p[j+1,i2]
                cl.append([-p[j, i], -p[j+1, i2]])
    # minimal symbol on parent edge: mn[i,y,j] <-> t[i][y][j] & no smaller y' with t[i][y'][j]
    mn = {}
    for i in range(k):
        for j in range(i+1, k):
            for y in range(m):
                mn[i, y, j] = nv()
                cl.append([-mn[i, y, j], t[i][y][j]])
                for y2 in range(y):
                    cl.append([-mn[i, y, j], -t[i][y2][j]])
                cl.append([mn[i, y, j], -t[i][y][j]] + [t[i][y2][j] for y2 in range(y)])
    for j in range(1, k-1):
        for i in range(j):
            for y in range(m):
                for y2 in range(y):
                    # p[j,i] & p[j+1,i] & mn[i,y,j] -> -mn[i,y2,j+1]
                    cl.append([-p[j, i], -p[j+1, i], -mn[i, y, j], -mn[i, y2, j+1]])
    import os
    with Solver(name=os.environ.get('SBSOLVER','cd15'), bootstrap_with=cl) as s:
        if budget is not None:
            s.conf_budget(budget); ok = s.solve_limited()
            if ok is None: return None, None
        else:
            ok = s.solve()
        if not ok: return False, None
        mod = set(l for l in s.get_model() if l > 0)
        delta = [[next(q2 for q2 in range(k) if t[q][y][q2] in mod) for y in range(m)] for q in range(k)]
        out = [next(c for c in range(ncol) if o[q][c] in mod) for q in range(k)]
        assert check_sim(trans, init, col, delta, out)
        return True, (delta, out)

def min_sb(trans, init, col):
    states, _ = reach(trans, init)
    for k in range(1, len(states)):
        ok, _ = decide_sb(trans, init, col, k)
        if ok: return k
    return len(states)

if __name__ == "__main__":
    tr = eval(sys.argv[1]); init = int(sys.argv[2]); k = int(sys.argv[3]); n = len(tr[0])
    col = [1 << v for v in range(n)] if (len(sys.argv) < 5 or sys.argv[4] == "id") else [1] + [2]*(n-1)
    t0 = time.time(); ok, _ = decide_sb(tr, init, col, k); print(ok, "%.1fs" % (time.time()-t0))
