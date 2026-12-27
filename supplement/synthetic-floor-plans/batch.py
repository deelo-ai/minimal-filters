"""python3 batch.py SPECS.jsonl OUT.jsonl TIME_LIMIT PAR [flags]
Runs analyse.py on every spec in a fresh process (ulimit -v 4 GB, wall timeout), resumable."""
import json
import os
import subprocess
import sys
from multiprocessing.pool import ThreadPool

HERE = os.path.dirname(os.path.abspath(__file__))
specs_f, out_f, tl, par = sys.argv[1], sys.argv[2], float(sys.argv[3]), int(sys.argv[4])
flags = sys.argv[5] if len(sys.argv) > 5 else "eu"
specs = [json.loads(l) for l in open(specs_f) if l.strip()]
done = set()
if os.path.exists(out_f):
    for l in open(out_f):
        try:
            done.add(json.dumps(json.loads(l)["spec"], sort_keys=True))
        except Exception:
            pass
todo = [s for s in specs if json.dumps(s, sort_keys=True) not in done]
print(f"{len(specs)} specs, {len(todo)} to do", file=sys.stderr)


def go(spec):
    key = json.dumps(spec, sort_keys=True)
    d = os.path.join(HERE, "runs", os.path.basename(out_f).replace(".jsonl", ""),
                     str(abs(hash(key)) % 10**10))
    cmd = f"ulimit -v 4000000; exec {sys.executable} {HERE}/analyse.py {d} '{json.dumps(spec)}' {tl} {flags}"
    try:
        p = subprocess.run(["bash", "-c", cmd], capture_output=True, text=True,
                           timeout=4 * tl + 180)
        lines = p.stdout.strip().splitlines()
        if lines:
            return lines[-1]
        return json.dumps({"spec": spec, "error": p.stderr[-300:]})
    except subprocess.TimeoutExpired:
        return json.dumps({"spec": spec, "error": "wall timeout"})


with ThreadPool(par) as P, open(out_f, "a") as out:
    for line in P.imap_unordered(go, todo):
        out.write(line + "\n")
        out.flush()
