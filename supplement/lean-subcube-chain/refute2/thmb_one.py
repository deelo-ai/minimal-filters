import sys
fam_s = sys.argv[3].split(',')
m, D = int(sys.argv[1]), int(sys.argv[2])
sys.argv = ['x', str(m), str(D), 'all']
exec(open('thmb_indep.py').read().replace('\nmain()\n', '\n'))
fam = [tuple(None if c == '*' else int(c) for c in s) for s in fam_s]
T = 2 ** (D + 1) - 1; P = sum(3 ** t for t in range(m + 1))
h = min_hit(fam, m); nodes, edges, cols, obs = spec_tree(fam, m, D)
print(fam_s, 'h', h, 'T', T, 'P_max', P)
import time
for k in [h*T+2, h*T+3, h*T+P+2, (h-1)*T+P+2]:
    t=time.time(); print('k', k, 'sim', has_sim(nodes, edges, cols, obs, k), f'{time.time()-t:.1f}s', flush=True)
