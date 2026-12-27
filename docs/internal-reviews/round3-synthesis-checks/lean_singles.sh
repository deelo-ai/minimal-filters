#!/bin/bash
# Needs lean/lake of leanprover/lean4:v4.38.0-rc2 on PATH (e.g. via elan) and the Mathlib build of the repository's lean/ project.
# Copies each Lean file next to this script, compiles the copy and writes out_<name>.txt here
# (the copies are not kept in the repository).
S="$(cd "$(dirname "$0")" && pwd)"
D="$S/../../../supplement"
cd "$S/../../../lean"
for f in exact-spec-gap-products/lean/GapClosure.lean exact-spec-cell-barrier/lean/CellCover.lean exact-spec-wildcard-barrier/lean/WeightClass.lean exact-spec-wildcard-barrier/lean/Wildcard.lean alias-free-worlds/lean/Pump.lean real-building-maps/lean/IdBeamsFull.lean wafr22-sso-open-half/lean/ProbeCollapse.lean wafr22-sso-open-half/lean/TrackerDeath.lean; do
  n=$(echo $f | tr / _)
  cp $D/$f $S/$n
  echo "== $f"; ( time timeout 1200 lake env lean $S/$n ) > $S/out_$n.txt 2>&1; echo "exit $?"; tail -15 $S/out_$n.txt
done
