#!/bin/bash
cd "$(dirname "$0")"
for s in 11 12; do timeout 1500 python3 test_struct2.py $s 400 rev > logs/big_rev_$s.txt 2>&1 & done
for s in 13 14; do timeout 1500 python3 test_struct2.py $s 400 oneway > logs/big_ow_$s.txt 2>&1 & done
wait
