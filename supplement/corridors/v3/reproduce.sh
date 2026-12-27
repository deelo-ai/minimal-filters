#!/bin/bash
# Reproduce the session-3 computations (except the long runs listed in README.md §8).
cd "$(dirname "$0")"
echo "== Theorem B*: letters = all rank-(n-1) partial injections (no permutation)"; python3 rankn1.py 5
echo "== Theorem B*: plus random nondeterministic letters and random colourings, n=4"; python3 bstar_nd.py 1 4 20
echo "== Theorem C: closure of the 2^(n-1) upper-segment cover under every monotone partial function"; python3 checkC.py 7
echo "== Theorem C: explicit estimator, product-BFS check on random corridor filters"; python3 simC.py 1 3000
echo "== Tightness: POI_n and PId_n (identity colours), n<=5"; python3 poi.py poi id 5; python3 poi.py pid id 5
echo "== PId with two colours collapses"; python3 poi.py pid 2c 4
echo "== Corridor with L/R moves only"; python3 ring.py line_LR id 5
echo "== Ring G_n (two letters): k=2^n-2 UNSAT"
for n in 4 5 6 7; do python3 orbsat.py G $n 2c $((2**n-2)) | tail -1; python3 orbsat.py G $n id $((2**n-2)) | tail -1; done
echo "== G_n plain encoding n<=5"; python3 t.py 4 G; python3 t.py 5 G
echo "== uniqueness of the optimum for G_4, G_5"; python3 popi_enum.py 4 15; python3 popi_enum.py 5 31
echo "== Lemma R data: families forced to contain all {x}<{x,y}"; python3 forced.py G 4; python3 forced.py G 5
echo "== Ring with rotation + landmark sensing"; python3 ring.py rot+notzero id 5; python3 chainorb.py rot+notzero 6 id 41,42 | grep k=
echo "== cross-validation of the orbit solver"; python3 xval_orb.py 1 40; python3 xval_orb.py 5 40
echo "== chainorb vs known values"; python3 chainorb.py G 6 2c 62,63 | grep k=
