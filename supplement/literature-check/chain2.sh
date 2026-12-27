while pgrep -f "sweep.py jobsall.tsv" >/dev/null; do sleep 20; done
python3 sweep.py jobs4.tsv >> sweep4.log 2>&1
