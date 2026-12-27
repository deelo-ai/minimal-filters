#!/bin/bash
# Needs lean/lake of leanprover/lean4:v4.38.0-rc2 on PATH (e.g. via elan) and the Mathlib build of the repository's lean/ project.
# The synthesiser ran this on a byte-identical copy of supplement/lean-headline/work (the copy is not kept);
# it now builds supplement/lean-headline/work directly.
D="$(cd "$(dirname "$0")/../../../../supplement/lean-headline/work" && pwd)"
cd "$D/../../../lean"
for f in "$@"; do
  echo "== $f"
  lake env bash -c "cd $D && LEAN_PATH=\$LEAN_PATH:$D/out lean --root=$D -o out/$f.olean $f.lean" 2>&1
done
