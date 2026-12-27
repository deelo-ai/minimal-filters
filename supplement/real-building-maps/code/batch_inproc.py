"""python3 -I batch_inproc.py SPECS.jsonl OUT.jsonl TL PAR FLAGS -- in-process pool (for the many
small HouseExpo instances); resumable; per-worker address-space limit 2.5 GB."""
import json, os, sys, hashlib, resource, traceback
from multiprocessing import Pool
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
specs_f, out_f, tl, par = sys.argv[1], sys.argv[2], float(sys.argv[3]), int(sys.argv[4])
flags = sys.argv[5] if len(sys.argv) > 5 else "ul"
RUNS = os.path.join(os.path.dirname(HERE), "runs", os.path.basename(out_f).replace(".jsonl", ""))


def init():
    resource.setrlimit(resource.RLIMIT_AS, (2_500_000_000, 2_500_000_000))


def go(spec):
    import analyse_real
    key = json.dumps(spec, sort_keys=True)
    d = os.path.join(RUNS, hashlib.md5(key.encode()).hexdigest()[:12])
    try:
        return json.dumps(analyse_real.analyse(spec, d, tl, flags), default=str)
    except BaseException as e:
        return json.dumps({"spec": spec, "error": repr(e)[:200]})


if __name__ == "__main__":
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
    with Pool(par, initializer=init, maxtasksperchild=50) as P, open(out_f, "a") as out:
        for line in P.imap_unordered(go, todo, chunksize=4):
            out.write(line + "\n")
            out.flush()
