"""Check of Lemma 2.2' (clause-variable game with the consistency patch) on random tiny PCPs.
A PCP: R in [nR], proof positions [nP], queries Q_j(R) (repetitions allowed), decision D(R,v).
 s(PCP) = max_pi Pr_R[D(R,pi|_R)=1]  (exact, all pi).
 G : edges (R,j), A-question R, B-question Q_j(R), Acc(R)={v:D(R,v)=1}, proj v->v_j.
 G': same with Acc'(R) = Acc(R) cap {v: v_j=v_j' whenever Q_j(R)=Q_j'(R)}.
Checked exactly (all strategies): val(G') = 1 iff s = 1;  val(G') <= val(G);
 val(G') <= 1 - (1-s)/q  (Lemma 2.2: loss >= (1-s)/q);
 in G' the predicate on admissible answers depends only on (R, b, x, y).
Usage: python3 check_cv_patch.py SEED TRIALS"""
import sys, random, itertools
rng = random.Random(int(sys.argv[1])); T = int(sys.argv[2])
st = dict(trials=0, s1=0, collide=0, strict=0)
def value(nR, nP, q, Qs, acc):
    best = 0
    for pi in itertools.product((0, 1), repeat=nP):          # optimal f_B = pi; f_A best per R
        won = 0
        for R in range(nR):
            bestR = 0
            for v in acc[R]:
                bestR = max(bestR, sum(1 for j in range(q) if v[j] == pi[Qs[R][j]]))
            won += bestR
        best = max(best, won)
    return best / (nR * q)
for tr in range(T):
    nR = rng.randint(1, 4); nP = rng.randint(1, 5); q = rng.choice([1, 2, 4])
    Qs = [[rng.randrange(nP) for _ in range(q)] for _ in range(nR)]
    V = list(itertools.product((0, 1), repeat=q))
    if rng.random() < 0.4:            # planted complete
        pi0 = [rng.randint(0, 1) for _ in range(nP)]
        D = [{v for v in V if rng.random() < 0.5} | {tuple(pi0[Qs[R][j]] for j in range(q))} for R in range(nR)]
    else:
        D = [{v for v in V if rng.random() < 0.4} for R in range(nR)]
    s = max(sum(1 for R in range(nR) if tuple(pi[Qs[R][j]] for j in range(q)) in D[R]) / nR
            for pi in itertools.product((0, 1), repeat=nP))
    cons = lambda R, v: all(v[j] == v[jj] for j in range(q) for jj in range(q) if Qs[R][j] == Qs[R][jj])
    acc1 = [sorted(D[R]) for R in range(nR)]
    acc2 = [sorted(v for v in D[R] if cons(R, v)) for R in range(nR)]
    v1 = value(nR, nP, q, Qs, acc1); v2 = value(nR, nP, q, Qs, acc2)
    assert (v2 == 1) == (s == 1), (tr, v2, s)
    assert v2 <= v1 + 1e-12
    assert v2 <= 1 - (1 - s) / q + 1e-12, (tr, v2, s, q)
    for R in range(nR):                # predicate depends only on (R,b,x,y)
        for j in range(q):
            for jj in range(q):
                if Qs[R][j] == Qs[R][jj]:
                    if j != jj: st['collide'] += 1
                    for v in acc2[R]: assert v[j] == v[jj]
    st['trials'] += 1; st['s1'] += (s == 1); st['strict'] += (v2 < v1 - 1e-12)
print('ALL OK', st)
