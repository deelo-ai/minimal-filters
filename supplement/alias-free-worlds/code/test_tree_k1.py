"""Corollary T: if every dock's component is a tree (labelled beam graph without cycles, loops or
parallel edges), min<=1 is decided in polynomial time by
  refuted(c) iff exists dock i, vertex a in comp(x_i): c notin col(a) u U_{j in Sup(i)} col(x_j . p_a)
where Sup(i) = tokens unkillable by closed walks at x_i, p_a = tree path x_i -> a.
Compared with exhaustive BFS on random reversible tree worlds (directional and undirected)."""
import sys, random
from world import check_sim
from structref import killable, base_graph, sccs
def tree_world(rng, n, ncomp, nlab, und, ncol, nstart):
    # random forest on n vertices with ncomp components; each edge gets a label; per-vertex labels distinct
    verts = list(range(n)); rng.shuffle(verts)
    comps = [verts[i::ncomp] for i in range(ncomp)]
    edges = []
    for C in comps:
        for t in range(1, len(C)):
            edges.append((C[rng.randrange(t)], C[t]))
    # letters: directional -> pairs (z, zbar); undirected -> involutions
    L = 2 * nlab if not und else nlab
    delta = [dict() for _ in range(L)]
    inv = [z ^ 1 for z in range(L)] if not und else list(range(L))
    for (u, v) in edges:
        for _ in range(50):
            if und:
                z = rng.randrange(L)
                if u not in delta[z] and v not in delta[z]:
                    delta[z][u] = v; delta[z][v] = u; break
            else:
                z = 2 * rng.randrange(nlab)
                if u not in delta[z] and v not in delta[z ^ 1]:
                    delta[z][u] = v; delta[z ^ 1][v] = u; break
    col = [frozenset({rng.randrange(ncol)} | ({rng.randrange(ncol)} if rng.random() < .25 else set())) for v in range(n)]
    return dict(n=n, delta=delta, inv=inv, col=col, V0=rng.sample(range(n), nstart), ncol=ncol)

def poly_refuted(W, c):
    delta = W['delta']; L = len(delta)
    for xi in W['V0']:
        nodes, E = base_graph(W, [[0] * L], xi, 0)
        comp = sccs(len(nodes), E, L)
        others = [x for x in W['V0'] if x != xi]
        sup = [x for x in others if not killable(W, E, comp, 0, x, L)]
        # BFS tree paths from x_i
        par = {0: None}; order = [0]; k = 0
        while k < len(order):
            u = order[k]; k += 1
            for z in range(L):
                v = E.get((u, z))
                if v is not None and v not in par: par[v] = (u, z); order.append(v)
        for v in order:
            w = []; x = v
            while par[x] is not None: x, z = par[x]; w.append(z)
            w = w[::-1]
            cols = set(W['col'][nodes[v][0]])
            for xj in sup:
                y = xj
                for z in w: y = delta[z][y]
                cols |= W['col'][y]
            if c not in cols: return True
    return False

def _main():
  seed, N = int(sys.argv[1]), int(sys.argv[2]); rng = random.Random(seed)
  st = {'agree': 0, 'mismatch': 0, 'min1': 0}
  for it in range(N):
      n = rng.randint(2, 12)
      W = tree_world(rng, n, rng.randint(1, 3), rng.randint(1, 3), rng.random() < .5, rng.choice([2, 3]), rng.randint(1, min(5, n)))
      for c in range(W['ncol']):
          ok, _ = check_sim(W, [[0] * len(W['delta'])], [c])
          r = poly_refuted(W, c)
          if r == (not ok): st['agree'] += 1
          else: st['mismatch'] += 1; print('MISMATCH', W, c)
          if ok: st['min1'] += 1
  print('tree k=1', seed, N, st)

if __name__=='__main__':
    _main()
