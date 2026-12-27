#!/bin/bash
# after the main ipa batch: re-run every unsolved / crashed ipa instance with TL 300 s, 4 GB
cd "$(dirname "$0")"
while pgrep -f "batch.py ../specs/ipa.jsonl" > /dev/null; do sleep 30; done
python3 -I - <<'PY'
import json
out = open("../specs/ipa_long.jsonl", "w")
for l in open("../csv/ipa.jsonl"):
    r = json.loads(l)
    if "error" in r or r.get("u_lb") != r.get("u_ub") or r.get("l_lb") != r.get("l_ub"):
        out.write(json.dumps(r["spec"]) + "\n")
PY
ULIM=4000000 python3 batch.py ../specs/ipa_long.jsonl ../csv/ipa_long.jsonl 300 2 ul
