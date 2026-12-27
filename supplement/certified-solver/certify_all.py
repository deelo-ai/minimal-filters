"""Certify every benchmark instance: python3 certify_all.py SUITE [PAR] > certs/SUITE.jsonl
Each instance: gen_cert.py in a fresh process (solve 60 s + certificate + independent check);
DRAT files larger than 20 MB are deleted after a successful check (size is recorded)."""
import json, os, subprocess, sys, shutil
from multiprocessing.pool import ThreadPool
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import bench
ALGO = os.path.dirname(os.path.abspath(__file__))

def go(sp):
    d = os.path.join(ALGO, "certs", sys.argv[1], "_".join(map(str, [sp[0]] + list(sp[1]))))
    try:
        p = subprocess.run([sys.executable, os.path.join(ALGO, "gen_cert.py"), d, json.dumps(sp), "60"],
                           capture_output=True, text=True, timeout=400)
        line = p.stdout.strip().splitlines()[-1] if p.stdout.strip() else json.dumps({"inst": sp, "error": p.stderr[-400:]})
    except subprocess.TimeoutExpired:
        line = json.dumps({"inst": sp, "error": "timeout 400s"})
    if os.path.isdir(d):
        for f in os.listdir(d):
            if f.endswith(".drat") and os.path.getsize(os.path.join(d, f)) > 20e6 and "CERTIFIED" in line:
                os.remove(os.path.join(d, f))
    return line

with ThreadPool(int(sys.argv[2]) if len(sys.argv) > 2 else 2) as P:
    for line in P.imap(go, bench.suite(sys.argv[1])):
        print(line, flush=True)
