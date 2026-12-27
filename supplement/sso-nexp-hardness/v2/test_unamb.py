"""python3 test_unamb.py l T N seed0 : random HCT instances; checks the unambiguous-spine pipeline
F -> F^P -> Bin'(F^P)."""
import sys, os, time
sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), '..'))
from sso_red import build, is_sso, brute_hct
from test_red import rand_inst
from unamb import *

l, T, N, s0 = map(int, sys.argv[1:5])
for seed in range(s0, s0 + N):
    t0 = time.time()
    nR = 1 + seed % 3
    A, Forb, Bad = rand_inst(l, T, nR, [0.15, 0.3, 0.45][seed % 3], 0.15, seed)
    F, k, sinks = build(l, T, A, Forb, Bad)
    P = spine_of_F(F)
    a1 = is_sso(F)[0]; a2 = spine_exact(F, P)[0]; a3 = unambiguous(F, P)
    G, PG = probe_spine(F, P)
    F2 = compress_all(F)
    b1 = same_spec(G, F2)[0]; b2 = is_sso(G)[0]; b3 = spine_exact(G, PG)[0]; b4 = unambiguous(G, PG)
    b5 = not unambiguous(F2, set(F2.col) - set())  # F^2 with all vertices final is ambiguous (sanity)
    B, PB, m = binz(G, PG, True)
    B0, _, _ = binz(G, PG, False)
    c1 = same_spec(B, B0)[0]; c2 = is_sso(B)[0]; c3 = spine_exact(B, PB)[0]; c4 = unambiguous(B, PB)
    fin1 = {v for v in PB if B.col[v] == '1'}; fin0 = PB - fin1
    c5 = unambiguous(B, fin1) and unambiguous(B, fin0)
    c6 = not unambiguous(B0, {v for v in B0.col})   # plain Bin with all-final is ambiguous (sanity)
    ok = all([a1, a2, a3, b1, b2, b3, b4, c1, c2, c3, c4, c5])
    print('seed', seed, 'l', l, 'T', T, '|V(F)|', len(F.col), '|V(G)|', len(G.col), '|V(Bin\')|', len(B.col),
          'F:sso,spine,unamb', a1, a2, a3, '| G=F^P: spec(F^P)=spec(F^2)', b1, 'sso', b2, 'spine', b3, 'unamb', b4,
          '| Bin\': spec=Bin', c1, 'sso', c2, 'spine', c3, 'unamb', c4, 'A0,A1 UFA', c5,
          '| sanity amb(F^2 all-final)', b5, 'amb(Bin all-final)', c6, 'OK' if ok else 'FAIL',
          round(time.time() - t0, 1), flush=True)
    assert ok
