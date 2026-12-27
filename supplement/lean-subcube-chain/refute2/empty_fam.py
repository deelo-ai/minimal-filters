# Claim (a) of Theorem B as worded in the summary omits "H nonempty". Test L(N) = {} , H = {}.
import sys
sys.argv = ['x', '1', '2', 'all']
src = open('thmb_indep.py').read().replace('\nmain()\n', '\n')
exec(src)
m, D = 1, 2
T = 2 ** (D + 1) - 1; P = sum(3 ** t for t in range(m + 1))
nodes, edges, cols, obs = spec_tree([], m, D)
claimed = 0 * T + P + 2
print('empty family: claimed upper bound P_max+|H|T+2 =', claimed, ' has_sim =', has_sim(nodes, edges, cols, obs, claimed))
k = claimed
while not has_sim(nodes, edges, cols, obs, k): k += 1
print('true min =', k)
