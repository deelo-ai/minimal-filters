#!/bin/bash
S="$(cd "$(dirname "$0")" && pwd)"; D="$S/../../../supplement"
echo "== gap-lp weight_class b N2 (fresh seed 7)"; cd $D/exact-spec-wildcard-barrier/code && timeout 900 python3 -B weight_class.py 7 200 2 > $S/gaplp_weight_b.txt 2>&1; echo "exit $?"; tail -6 $S/gaplp_weight_b.txt
echo "== gap-lp wildcard full seed 9"; timeout 900 python3 -B wildcard_check.py 9 30 2 full > $S/gaplp_wild.txt 2>&1; echo "exit $?"; tail -4 $S/gaplp_wild.txt
echo "== gap-lp verify CA70"; timeout 300 python3 -B verify_ca.py ../refute1/ca510_N70.txt 5 > $S/gaplp_ca.txt 2>&1; tail -3 $S/gaplp_ca.txt
echo "== gap-lc compactfam 5"; cd $D/exact-spec-cell-barrier/code && timeout 900 python3 -B compactfam.py 5 > $S/gaplc_compact.txt 2>&1; echo "exit $?"; tail -8 $S/gaplc_compact.txt
echo "== rev-polyk certcheck seed 41"; cd $D/alias-free-worlds/code && timeout 900 python3 -B certcheck.py 41 150 oneway > $S/rp_cc.txt 2>&1; echo "exit $?"; tail -8 $S/rp_cc.txt
echo "== sso-r1 par2 rest/full"; cd $D/wafr22-sso-open-half/refute2 && timeout 900 python3 -B runE2.py par2 n rest > $S/ssor1_rest.txt 2>&1; tail -3 $S/ssor1_rest.txt; timeout 1200 python3 -B runE2.py par2 n full > $S/ssor1_full.txt 2>&1; tail -4 $S/ssor1_full.txt
echo "== gap-closure nolo K2,C4"; cd $D/exact-spec-gap-products/code3 && for g in K2 C4; do timeout 600 python3 -B graphs_nolo.py $g > $S/gc_nolo_$g.txt 2>&1; tail -3 $S/gc_nolo_$g.txt; done
