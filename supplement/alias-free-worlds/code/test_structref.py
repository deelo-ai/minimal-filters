import sys, random
from world import *
from structref import refute
def oneway_world(rng, n, L, density, ncol, nstart):
    delta = []
    for _ in range(L):
        dom = [v for v in range(n) if rng.random() < density]
        delta.append(dict(zip(dom, rng.sample(range(n), len(dom)))))
    col = [frozenset({rng.randrange(ncol)} | ({rng.randrange(ncol)} if rng.random() < .3 else set())) for v in range(n)]
    return dict(n=n, delta=delta, inv=None, col=col, V0=rng.sample(range(n), nstart), ncol=ncol)
def main(seed, N, mode):
  rng = random.Random(seed)
  stats = {'agree': 0, 'refuted': 0, 'sim': 0}
  for it in range(N):
      n = rng.randint(2, 7)
      if mode == 'rev':
          W = random_world(rng, n, rng.randint(1, 2), rng.randint(0, 1), rng.choice([.5, .7, .9, 1.0]), rng.choice([2, 3]), rng.randint(1, min(4, n)))
          check_rev(W)
      else:
          W = oneway_world(rng, n, rng.randint(1, 3), rng.choice([.5, .7, .9, 1.0]), rng.choice([2, 3]), rng.randint(1, min(4, n)))
      k = rng.randint(1, 3); L = len(W['delta'])
      Dt = [[rng.randrange(k) for _ in range(L)] for _ in range(k)]
      Dout = [rng.randrange(W['ncol']) for _ in range(k)]
      ok, wit = check_sim(W, Dt, Dout)
      r = refute(W, Dt, Dout)
      if r == (not ok):
          stats['agree'] += 1
      else:
          print('MISMATCH', it, 'bfs_ok', ok, 'struct_refuted', r, W, Dt, Dout, wit); sys.exit(1)
      stats['refuted' if r else 'sim'] += 1
  print(mode, seed, N, stats)

if __name__=='__main__':
    main(int(sys.argv[1]), int(sys.argv[2]), sys.argv[3])
