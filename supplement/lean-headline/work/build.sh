#!/bin/bash
# Needs lean/lake of leanprover/lean4:v4.38.0-rc2 on PATH (e.g. via elan) and the Mathlib build of the repository's lean/ project.
# With no arguments it builds all 23 modules of the headline theorem in dependency order and
# finishes with the axiom audit Audit3.
D="$(cd "$(dirname "$0")" && pwd)"
[ $# -eq 0 ] && set -- SSOCover SubcubeCore Gray GrayFacts Tiling ThmBDefs ThmBUpper ThmBLower EndToEnd \
  ThmBSSO NonVacuity ThmBFin BinMod ExtraMod Machine EdgeIdx LemmaN2 TheoremC Headline Size Acyclic Main \
  Finite Audit3
mkdir -p "$D/out"
cd "$D/../../../lean"
for f in "$@"; do
  echo "== $f"
  lake env bash -c "cd $D && LEAN_PATH=\$LEAN_PATH:$D/out lean --root=$D -o out/$f.olean $f.lean" 2>&1
done
