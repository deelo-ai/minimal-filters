"""Figure-ready CSVs.  python3 -I figs.py   (reads csv/*_rows.csv, csv/grid*.jsonl, csv/idbeam_small6.jsonl,
csv/ipa_long.jsonl if present: long re-runs replace the 60 s results of the same spec)."""
import csv, json, math, os
B = os.path.join(os.path.dirname(os.path.abspath(__file__)), "../csv/")


def bits(x):
    try:
        x = int(x)
    except Exception:
        return ""
    return 0 if x <= 1 else math.ceil(math.log2(x))


def w(name, rows):
    if not rows:
        return
    keys = list(dict.fromkeys(k for r in rows for k in r))
    with open(B + name, "w", newline="") as fh:
        d = csv.DictWriter(fh, keys); d.writeheader(); d.writerows(rows)
    print(name, len(rows))


def overview(src_rows, tag):
    out = []
    for r in src_rows:
        if r.get("error"):
            out.append(dict(src=tag, map=r["map"], sens=r["sens"], task=r["task"], seed=r["seed"], error=r["error"]))
            continue
        out.append(dict(src=tag, map=r["map"], sens=r["sens"], task=r["task"], seed=r["seed"], n=r["g_n"],
                        doors=r["nd"], adj_pairs=r["g_P"], triangles=r["g_tri"], Y=r["Y"], reach=r["reach"],
                        U_lb=r["u_lb"], U_ub=r["u_ub"], U_opt=r["u_opt"], L_lb=r["l_lb"], L_ub=r["l_ub"],
                        L_opt=r["l_opt"], bits_bitset=r["g_n"], bits_tracker=bits(r["reach"]),
                        bits_U=bits(r["u_ub"]) if r["u_opt"] == "1" else "", bits_L=bits(r["l_ub"]) if r["l_opt"] == "1" else "",
                        t_U=r["u_t"], t_L=r["l_t"]))
    return out


if __name__ == "__main__":
    ipa = list(csv.DictReader(open(B + "ipa_rows.csv")))
    if os.path.exists(B + "ipa_long_rows.csv"):
        lr = {(r["map"], r["sens"], r["task"], r["seed"]): r for r in csv.DictReader(open(B + "ipa_long_rows.csv"))}
        def merge(r):
            l = lr.get((r["map"], r["sens"], r["task"], r["seed"]))
            if l is None or l.get("error"):
                return r
            if r.get("error"):
                return l
            m = dict(r)
            for k in ("u", "l"):          # best certified interval of the two runs
                lbs = [int(x[k + "_lb"]) for x in (r, l) if x[k + "_lb"] not in ("", None)]
                ubs = [int(x[k + "_ub"]) for x in (r, l) if x[k + "_ub"] not in ("", None)]
                m[k + "_lb"] = str(max(lbs)) if lbs else ""
                m[k + "_ub"] = str(min(ubs)) if ubs else ""
                m[k + "_opt"] = str(int(bool(lbs) and bool(ubs) and max(lbs) == min(ubs)))
            return m
        ipa = [merge(r) for r in ipa]
    w("fig1_ipa_overview.csv", overview(ipa, "ipa"))
    he = list(csv.DictReader(open(B + "he_rows.csv")))
    w("fig2_houseexpo.csv", overview(he, "houseexpo"))
    t1 = []
    for r in ipa + he:
        if r["sens"] == "id" and r["task"] == "room" and not r.get("error"):
            t1.append(dict(map=r["map"], src=r["src"], n=r["g_n"], comps=r["g_ncomp"], adj_pairs=r["g_P"],
                           triangles=r["g_tri"], triangle_pairs=r["g_tpairs"], pred_if_trianglefree=r["g_pred_trifree"],
                           reach=r["reach"], U_lb=r["u_lb"], U_ub=r["u_ub"]))
    w("fig4_theorem1_realmaps.csv", t1)
    g = []
    for f in ("grid.jsonl", "gridL.jsonl"):
        if os.path.exists(B + f):
            for l in open(B + f):
                r = json.loads(l)
                s = r["spec"]
                g.append(dict(map=s["map"], mode=s["mode"], cell_m=s["cell"], file=f, cells=r.get("cells"), rooms=r.get("rooms"),
                              reach=r.get("reach"), bisim=r.get("bisim"), U_lb=r.get("u_lb"), U_ub=r.get("u_ub"), t_U=r.get("u_t"),
                              L_lb=r.get("l_lb"), L_ub=r.get("l_ub"), t_L=r.get("l_t"), error=r.get("error", "")))
    w("fig3_grid_contact.csv", g)
    sm = [json.loads(l) for l in open(B + "idbeam_small6.jsonl") if l.startswith("{")]
    w("fig5_idbeam_smallgraphs.csv", [dict(n=r["n"], m=len(r["E"]), triangles=r["tri"], min=r["min"], min_minus_n=r["min"] - r["n"],
                                            edges=" ".join(f"{a}-{b}" for a, b in r["E"])) for r in sm])
