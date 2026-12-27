"""Check the wildcard identity  h(F(Phi)) = 2A + min_sigma tau_A(Viol_Phi(sigma))  on random
block-clause instances (generalised N1 encoding with false literal BOT=111 and free blocks).
From scratch. Usage: python3 wildcard_check.py SEED COUNT N full|cand
  N    : number of address bits (A = 2^N addresses), active block act(a) = a (B = 2^N blocks)
         or, with env HASH=1, act(a) = a mod 2^(N-1) (blocks shared by two addresses)
  full : h by SAT over ALL 2^m points (m = N + 3B); cand: over the 8 clean points per address
"""
import sys, os, itertools, random
from pysat.solvers import Cadical153
from pysat.card import CardEnc, EncType
from scipy.optimize import linprog
import numpy as np

GAMMA = ['0**', '1**', '*0*', '*1*', '**0', '**1', '*01']
T = {0: '11*', 1: '1*1'}
BOT = '111'

def contains(p, s):
    return all(c == '*' or c == x for c, x in zip(p, s))

def build(N, rng, nclauses, share):
    A = 1 << N
    B = A if not share else max(1, A // 2)
    act = (lambda a: a) if not share else (lambda a: a % B)
    addrs = [format(a, '0%db' % N) for a in range(A)]
    fam = set()
    for a in range(A):
        for g in GAMMA:
            blocks = ['111'] * B
            blocks[act(a)] = g
            fam.add(addrs[a] + ''.join(blocks))
    clauses = []  # (alpha string, block contents list)
    for _ in range(nclauses):
        d = rng.choice([0, 1, 1, 2, 2, N])
        free = set(rng.sample(range(N), min(d, N)))
        base = [rng.choice('01') for _ in range(N)]
        alpha = ''.join('*' if i in free else base[i] for i in range(N))
        contents = []
        for b in range(B):
            r = rng.random()
            contents.append('T0' if r < .4 else 'T1' if r < .8 else 'BOT' if r < .97 else 'STAR')
        clauses.append((alpha, contents))
        enc = {'T0': T[0], 'T1': T[1], 'BOT': BOT, 'STAR': '***'}
        fam.add(alpha + ''.join(enc[c] for c in contents))
    return A, B, act, addrs, sorted(fam), clauses

def semantics(N, A, act, addrs, clauses):
    """each clause -> (lits set, bots set) or None if trivially true (a '*' active block)"""
    out = []
    for alpha, contents in clauses:
        lits, bots, triv = set(), set(), False
        for a in range(A):
            if contains(alpha, addrs[a]):
                c = contents[act(a)]
                if c == 'STAR': triv = True
                elif c == 'BOT': bots.add(a)
                else: lits.add((a, int(c[1])))
        if not triv: out.append((lits, bots))
    return out

def min_transversal(sets, A):
    if not sets: return 0
    for k in range(0, A + 1):
        for W in itertools.combinations(range(A), k):
            Ws = set(W)
            if all(s & Ws for s in sets): return k
    return None

def rhs(A, sem):
    best = None
    for sig in itertools.product([0, 1], repeat=A):
        viol = [ {a for a, _ in lits} | bots for lits, bots in sem
                 if not any(sig[a] == l for a, l in lits)]
        if any(len(s) == 0 for s in viol): continue  # clause with no address: unhittable
        t = min_transversal(viol, A)
        best = t if best is None else min(best, t)
    return None if best is None else 2 * A + best

def h_sat(fam, pts, ub):
    inc = [[j + 1 for j, s in enumerate(pts) if contains(p, s)] for p in fam]
    if any(len(r) == 0 for r in inc): return None
    k = ub
    def feas(k):
        card = CardEnc.atmost(lits=list(range(1, len(pts) + 1)), bound=k, top_id=len(pts), encoding=EncType.seqcounter)
        with Cadical153(bootstrap_with=inc + card.clauses) as s:
            return s.solve()
    # descend from an upper bound
    assert feas(k), 'upper bound infeasible?'
    while k > 0 and feas(k - 1): k -= 1
    return k

def tau_star(fam, pts):
    Amat = np.array([[1.0 if contains(p, s) else 0.0 for s in pts] for p in fam])
    res = linprog(np.ones(len(pts)), A_ub=-Amat, b_ub=-np.ones(len(fam)), bounds=(0, None), method='highs')
    return res.fun

def main():
    seed, count, N, mode = int(sys.argv[1]), int(sys.argv[2]), int(sys.argv[3]), sys.argv[4]
    share = os.environ.get('HASH') == '1'
    rng = random.Random(seed)
    stats = {'ok': 0, 'gap>0': 0, 'unhittable': 0}
    ratios = []
    for it in range(count):
        A, B, act, addrs, fam, clauses = build(N, rng, rng.randint(1, 3 * (1 << N)), share)
        sem = semantics(N, A, act, addrs, clauses)
        r = rhs(A, sem)
        m = N + 3 * B
        if mode == 'full':
            pts = [''.join(t) for t in itertools.product('01', repeat=m)]
        else:
            pts = []
            for a in range(A):
                for w in itertools.product('01', repeat=3):
                    blocks = ['111'] * B; blocks[act(a)] = ''.join(w)
                    pts.append(addrs[a] + ''.join(blocks))
        h = h_sat(fam, pts, 3 * A) if r is not None else None
        if r is None:
            stats['unhittable'] += 1
            assert h is None
            continue
        assert h == r, (it, h, r, clauses)
        ts = tau_star(fam, pts) if (mode == 'cand') else None
        stats['ok'] += 1
        if h > 2 * A: stats['gap>0'] += 1
        ratios.append((h - 2 * A, ts))
        print(f'it={it} N={N} A={A} B={B} m={m} |fam|={len(fam)} h={h} 2A+tau_min={r}' + (f' tau*={ts:.4f}' if ts is not None else ''), flush=True)
    print('SUMMARY', stats, 'max extra', max((x for x, _ in ratios), default=0))

if __name__ == '__main__':
    main()
