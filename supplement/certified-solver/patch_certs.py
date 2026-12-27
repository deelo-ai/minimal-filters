"""Re-run certification for rows of certs/SUITE.jsonl that have no CERTIFIED line
(generator crash / timeout), with a longer limit; rows are replaced and marked rerun.
python3 patch_certs.py SUITE [timeout_s]"""
import json, os, subprocess, sys
ALGO = os.path.dirname(os.path.abspath(__file__))
s = sys.argv[1]; to = float(sys.argv[2]) if len(sys.argv) > 2 else 1200
p = os.path.join(ALGO, "certs", s + ".jsonl")
rows = [json.loads(l) for l in open(p)]
for i, r in enumerate(rows):
    if "CERTIFIED" in str(r.get("checker", "")): continue
    sp = r["inst"]
    d = os.path.join(ALGO, "certs", s, "_".join(map(str, [sp[0]] + list(sp[1]))))
    try:
        q = subprocess.run([sys.executable, os.path.join(ALGO, "gen_cert.py"), d, json.dumps(sp), "60"],
                           capture_output=True, text=True, timeout=to)
        new = json.loads(q.stdout.strip().splitlines()[-1])
    except Exception as e:
        new = {"inst": sp, "error": "rerun failed: " + repr(e)[:200]}
    new["rerun"] = True
    rows[i] = new
    print(sp, new.get("checker", new.get("error")))
with open(p, "w") as f:
    for r in rows: f.write(json.dumps(r) + "\n")
