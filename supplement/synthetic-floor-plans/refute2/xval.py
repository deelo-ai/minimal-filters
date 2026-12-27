"""Re-derive min(F) with my own minsat for solved instances (reach<=RMAX): check k=lb-1 UNSAT, k=lb SAT."""
import sys, json, glob
sys.path.insert(0, '.')
import minsat, export
out = open(sys.argv[2], 'w'); RMAX = int(sys.argv[3]); part, nparts = map(int, sys.argv[4].split('/'))
rows = []
for f in sys.argv[1].split(','):
    for line in open(f):
        r = json.loads(line)
        if r.get('union_lb') is not None and r.get('union_lb') == r.get('union_ub') and r.get('reach', 999) <= RMAX:
            rows.append(r)
for i, r in enumerate(rows):
    if i % nparts != part: continue
    try:
        J = export.export(r['spec'])
    except Exception as e:
        out.write(json.dumps({'spec': r['spec'], 'err': repr(e)}) + '\n'); continue
    n, Y, V0, succ, col = minsat.load(J)
    minsat.YIDX = {y: j for j, y in enumerate(Y)}
    L, d, W = minsat.beliefs(n, Y, V0, succ); minsat.WORD = W
    C = [frozenset(c for v in S for c in col[v]) for S in L]
    cols = sorted(set().union(*C)); bad = minsat.incompat(L, d, C); cl = minsat.greedy_clique(len(L), bad, 30)
    lb = r['union_lb']; res = {}
    for k in (lb - 1, lb):
        if k < 1: res[k] = False; continue
        if k < len(cl): res[k] = False; continue
        rr, t, D = minsat.solve_k(L, d, C, cols, k, cl, 40)
        if rr: assert minsat.verify(L, d, C, D)
        res[k] = rr
    agree = (res[lb - 1] is False) and (res[lb] is True)
    out.write(json.dumps({'spec': r['spec'], 'reach': len(L), 'their_reach': r.get('reach'), 'lb': lb, 'res': {str(a): b for a, b in res.items()}, 'agree': agree}) + '\n'); out.flush()
