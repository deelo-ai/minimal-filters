#!/bin/bash
# localisation-status reporter (exact task) for crash robots; waits for grid_batch.sh
cd "$(dirname "$0")"
while pgrep -f grid_batch.sh > /dev/null; do sleep 20; done
OUT=../csv/gridL.jsonl
MAPS="Freiburg101_scan Freiburg52_scan Freiburg79_scan NLB lab_a_scan lab_b_scan lab_c_scan lab_d_scan lab_f_scan lab_intel lab_ipa office_a office_b office_c office_d office_e office_f office_g office_h office_i"
for cfg in "crash 1.0" "crash 0.5"; do for m in $MAPS; do echo "$m $cfg"; done; done | \
xargs -P 2 -L 1 bash -c 'grep -q "\"map\": \"$0\", \"mode\": \"$1\", \"cell\": $2" '$OUT' 2>/dev/null && exit 0; r=$( (ulimit -v 3000000; timeout 900 python3 -I grid_run.py ../runs/gridL/$0_$1_$2 $0 $1 $2 120 l) 2>&1 | tail -1); case "$r" in "{"*) echo "$r" >> '$OUT';; *) echo "{\"spec\": {\"map\": \"$0\", \"mode\": \"$1\", \"cell\": $2}, \"error\": \"$(echo $r | tr -d \\\" | cut -c1-100)\"}" >> '$OUT';; esac'
