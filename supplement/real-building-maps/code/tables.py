"""Markdown tables + figure-ready CSVs from csv/*_rows.csv.  python3 -I tables.py"""
import csv, math, statistics as st, collections, os, json
import os
B = os.path.join(os.path.dirname(os.path.abspath(__file__)), "../csv/")


def load(f):
    return [r for r in csv.DictReader(open(B + f))]


def num(x):
    try:
        return float(x)
    except Exception:
        return None


def bits(x):
    return 0 if x <= 1 else math.ceil(math.log2(x))


def med(v):
    v = [x for x in v if x is not None]
    return round(st.median(v), 2) if v else None


def group_table(rows, keyf, title, sensorder):
    out = [f"### {title}", "", "| group | sensing | inst | U solved | L solved | med n | med reach | med U (all lb) | med U solved | med reach/U | med bits saved (tracker->U) | max reach | p95 time U [s] |", "|" + "---|" * 13]
    g = collections.defaultdict(list)
    for r in rows:
        if r.get("error"):
            g[(keyf(r), r["sens"])].append(None)
            continue
        g[(keyf(r), r["sens"])].append(r)
    for (k, s) in sorted(g, key=lambda x: (str(x[0]), sensorder.index(x[1]) if x[1] in sensorder else 99)):
        v = g[(k, s)]
        ok = [r for r in v if r]
        us = [r for r in ok if r["u_opt"] == "1"]
        ls = [r for r in ok if r["l_opt"] == "1"]
        reach = [num(r["reach"]) for r in ok]
        ratio = [num(r["reach"]) / num(r["u_lb"]) for r in us]
        bs = [bits(num(r["reach"])) - bits(num(r["u_lb"])) for r in us]
        ts = sorted(num(r["u_t"]) or 0 for r in ok)
        p95 = ts[int(0.95 * (len(ts) - 1))] if ts else None
        out.append(f"| {k} | {s} | {len(v)} | {len(us)} | {len(ls)} | {med([num(r['n']) for r in ok])} | {med(reach)} | "
                   f"{med([num(r['u_lb']) for r in ok])} | {med([num(r['u_lb']) for r in us])} | {med(ratio)} | {med(bs)} | "
                   f"{max(reach) if reach else None} | {p95} |")
    return "\n".join(out) + "\n"


if __name__ == "__main__":
    md = []
    so = ["id", "iddir", "compass", "place", "pcompass", "cat", "ccompass", "idP@0.25", "idP@0.5", "idP@0.75"]
    ipa = load("ipa_rows.csv")
    for t in ["room", "place"]:
        md.append(group_table([r for r in ipa if r["task"] == t], lambda r: "ipa-20", f"ipa maps, task {t}", so))
    he = load("he_rows.csv")

    def hb(r):
        n = int(r["g_n"])
        return "03-05" if n <= 5 else ("06-09" if n <= 9 else "10+")
    for t in ["room", "place"]:
        md.append(group_table([r for r in he if r["task"] == t], hb, f"HouseExpo, task {t}, by #regions", so))
    open(B + "tables.md", "w").write("\n".join(md))
    print("\n".join(md))
