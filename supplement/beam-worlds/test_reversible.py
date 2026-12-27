"""The union-of-DFAs instance F_U (Theorem 3) made two-way (reversible deterministic world:
every beam distinguishable within its room, directional, start unknown among the docks).
Computes min of the two-way world for the l=1 instances and compares with 5*2^l+1."""
import sys
from itertools import product
from filt import Filter, determinize, min_states, sim_exists, greedy_clique, sim_exists_fixed
from oneway import FU, split_f
from hard import trie_nfa, dup_sinks
from world import bar
def two_way(F):
    E = set(); Z = list(F.Z) + [bar(z) for z in F.Z]
    for (u, z, v) in F.E:
        E.add((u, z, v)); E.add((v, bar(z), u))
    return Filter(F.V, F.V0, Z, E, F.col, F.C)
if __name__ == '__main__':
  for name, l, Ec in [('l1edge', 1, {('0', '1'), ('1', '0')}), ('l1empty', 1, set())]:
      F = dup_sinks(split_f(FU(trie_nfa(l, Ec), l)))
      R = two_way(F)
      for u in R.V:
          for z, vs in R.succ[u].items(): assert len(vs) <= 1, 'two-way world not deterministic'
      det = determinize(R)
      print(name, 'one-way min =', min_states(F), '; two-way reversible world |Det|=%d' % len(det['states']), flush=True)
      for k in range(5 * 2 ** l + 1, 40):
          if sim_exists(R, k, det):
              print('   two-way min =', k, flush=True); break
          print('   no simulator with', k, 'states', flush=True)
