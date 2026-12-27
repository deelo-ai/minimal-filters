# Compare L(F) and C(F,.) of the claimant's built filter with MY table spec (spec_sat.build).
import sys, itertools
import os
sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), '..'))
from tiling_red import Inst, build_filter
from spec_sat import build
def conv(y):
    if y in ('0','1'): return int(y)
    if y == 'inv': return 'W'
    if isinstance(y, tuple) and y[0] == 's': return ('sg', y[1])
    return y
def convc(c):
    return c
import random
rnd = random.Random(1); bad = 0
for n, m in [(1,2),(1,3),(2,2)]:
  T = list(range(1, m+1))
  for it in range(3):
    H = [p for p in itertools.product(T,T) if rnd.random()<.5]; Vr=[p for p in itertools.product(T,T) if rnd.random()<.5]; t0=rnd.choice(T)
    I = Inst(T, H, Vr, t0, n); V,V0,Y,delta,colour = build_filter(I)
    from filtertools import Filter
    F = Filter(V,V0,Y,delta,colour)
    nd = sum(1 for (v,y),ts in delta.items() if len(ts)>1)
    spec = build(T, H, Vr, t0, n)
    # enumerate L(F)
    got = {}; stack = [((), F.V0)]
    while stack:
        s, S = stack.pop()
        got[s] = F.Cunion(S)
        for y in F.Y:
            S2 = F.step(S, y)
            if S2: stack.append((s + (conv(y),), S2))
    if set(got) != set(spec):
        print('LANG MISMATCH', n, m, len(got), len(spec), list(set(got)^set(spec))[:5]); bad += 1; continue
    # outputs: check singleton and consistent bijection between colour names
    mp = {}
    for s, C in got.items():
        if len(C) != 1: print('not SSO', s, C); bad += 1; break
        c = next(iter(C)); o = spec[s]
        if mp.setdefault(o, c) != c: print('OUTPUT MISMATCH', s, o, c, mp[o]); bad += 1; break
    if len(set(mp.values())) != len(mp): print('non-injective colour map'); bad += 1
    print(n, m, H, Vr, t0, '|L|', len(got), 'colours', len(mp), '|V|', len(V), 'nondet', nd, 'ok')
print('bad', bad)
