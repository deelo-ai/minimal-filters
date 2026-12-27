"""Scaling of lazy vs eager on the coupled-nuisance corridor family.
python3 scale.py PAR > res2/scale.jsonl   (cap 300 s per run)"""
import json, sys
from multiprocessing.pool import ThreadPool
import os
sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), "."))
from runner import run
specs = [("nuis", ["corr", n, s, 0.5, pd]) for pd in (0.15, 0.05) for n in (16, 24, 32, 48, 64) for s in (0,)]
jobs = [(sp, m) for sp in specs for m in ("lazy", "eager")]
def go(j):
    sp, m = j
    return {"inst": sp, "method": m, **run(sp, m, 300.0)}
with ThreadPool(int(sys.argv[1])) as P:
    for r in P.imap(go, jobs):
        print(json.dumps(r), flush=True)
