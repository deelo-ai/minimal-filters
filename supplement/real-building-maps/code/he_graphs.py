"""python3 he_graphs.py N SEED OUTDIR : region graphs of N random HouseExpo plans (cached)."""
import json, os, random, sys
from multiprocessing import Pool
import regions
N, seed, out = int(sys.argv[1]), int(sys.argv[2]), sys.argv[3]
os.makedirs(out, exist_ok=True)
ids = sorted(f[:-5] for f in os.listdir(regions.HE_DIR) if f.endswith(".json"))
sample = random.Random(seed).sample(ids, N)


def go(h):
    p = os.path.join(out, h + ".json")
    if os.path.exists(p):
        return h, None
    try:
        g, _ = regions.load_houseexpo(h)
        json.dump(g, open(p, "w"))
        return h, len(g["rooms"])
    except Exception as e:
        return h, "ERR " + repr(e)[:80]


with Pool(2) as P:
    for h, r in P.imap_unordered(go, sample, chunksize=8):
        if isinstance(r, str):
            print(h, r, flush=True)
