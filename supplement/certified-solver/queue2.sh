#!/bin/bash
# deepening round: lazy and eager under identical conditions (cap 60 s, 2+2 parallel)
cd "$(dirname "$0")"
M=$1
for s in lit box e2 nuis sso hyp loc ring; do
  python3 bench.py $s $M 60 2 > res2/${s}_$M.tmp 2> res2/${s}_$M.err; mv res2/${s}_$M.tmp res2/${s}_$M.jsonl
done
echo done > res2/$M.done
