#!/bin/bash
# Needs lean/lake of leanprover/lean4:v4.38.0-rc2 on PATH (e.g. via elan) and the Mathlib build of the repository's lean/ project.
# usage: runlean.sh ABSOLUTE_LEAN_FILE ABSOLUTE_OUTPUT_FILE
cd "$(dirname "$0")/../../../lean"
f=$1; o=$2
( time lake env lean $f ) > $o 2>&1
