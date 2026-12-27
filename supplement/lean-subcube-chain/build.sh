#!/bin/bash
# usage: build.sh File1 File2 ...   (compiles each, in order, to out/<File>.olean)
# Needs lean/lake of leanprover/lean4:v4.38.0-rc2 on PATH (e.g. via elan) and the Mathlib build of the repository's lean/ project.
D="$(cd "$(dirname "$0")" && pwd)"
cd "$D/../../lean"
for f in "$@"; do
  echo "== $f"
  lake env bash -c "cd $D && LEAN_PATH=\$LEAN_PATH:$D/out lean --root=$D -o out/$f.olean $f.lean" 2>&1
done
