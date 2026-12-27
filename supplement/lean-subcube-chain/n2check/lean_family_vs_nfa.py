"""Cross-check: the Lean family `TilingN1.family I` (Tiling.lean / SubcubeCore.lean, binary k)
transcribed literally into Python, versus the language of the round-1 Lemma N.2 automaton
(supplement/subcube-hit/nexp/subcube_nexp.py, nfa_language), under an explicit coordinate bijection e.
If they agree, the paper automaton discharges hypothesis hN of EndToEnd.tiling_iff_pfdm(_fin)
(with that e) on the instance.  usage: python3 lean_family_vs_nfa.py SEED COUNT n maxd"""
import sys, random, os
MUT = os.environ.get('MUTANT', '')
sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), '../../subcube-hit/nexp'))
import subcube_nexp as P   # round-1 code: Inst, rand_inst, family_semantic, nfa_language

def lean_gray(n, x):      # Gray.gray: (n+1, x) = [2^n <= x] :: gray n (x if x<2^n else 2^{n+1}-1-x)
    if n == 0: return []
    h = 2 ** (n - 1)
    return [h <= x] + lean_gray(n - 1, x if x < h else 2 ** n - 1 - x)

GADGET = [(0,None,None),(1,None,None),(None,0,None),(None,1,None),(None,None,0),(None,None,1),(None,0,1)]
def T(l): return (1,1,None) if l == 0 else (1,None,1)          # T false = 11*, T true = 1*1

def lean_family(inst):
    n, beta, b, N = inst.n, inst.beta, inst.b, 2 ** inst.n
    AB = [('x',i) for i in range(n)] + [('y',i) for i in range(n)] + [('k',i) for i in range(beta)]
    J = [(px,py,k) for px in (0,1) for py in (0,1) for k in range(b)]
    code = lambda t: tuple(inst.code(t))                       # Inst.code : Fin d -> (Fin b -> Bool)
    def enc(x, y, k):
        gx, gy = lean_gray(n, x), lean_gray(n, y)
        a = {}
        for i in range(n): a[('x',i)] = int(gx[i]); a[('y',i)] = int(gy[i])
        if MUT == 'grayk':                                      # mutant: round-1 Lean (Gray-coded k)
            gk = lean_gray(beta, k)
            for i in range(beta): a[('k',beta-1-i)] = int(gk[i])
        else:
            for i in range(beta): a[('k',i)] = (k >> i) & 1    # binF: bit i = testBit k i
        return tuple(a[c] for c in AB)
    dec = {enc(x,y,k): (x,y,k) for x in range(N) for y in range(N) for k in range(b)}
    assert len(dec) == N*N*b
    act = lambda a: (dec[a][0] % 2, dec[a][1] % 2, dec[a][2])
    def hits(a, alpha): return all(al is None or al == ai for ai, al in zip(a, alpha))
    fam = set()
    for a in dec:                                               # P1 (gadPat)
        for g in GADGET:
            blk = {j: (g if j == act(a) else (1,1,1)) for j in J}
            fam.add((a, tuple(blk[j] for j in J)))
    def clausepat(alpha, lit):
        blk = {j: (None,None,None) for j in J}
        seen = {}
        for a in dec:
            if hits(a, alpha):
                j = act(a); assert j not in seen; seen[j] = a     # WF
                blk[j] = T(lit(a))
        fam.add((tuple(alpha), tuple(blk[j] for j in J)))
    rng = range(N)
    for k in range(b):                                          # P2
        clausepat(enc(0,0,k), lambda a, k=k: code(inst.t0)[k])
    gx = lambda x: [int(v) for v in lean_gray(n, x)]
    def a3(x, y): return gx(x) + gx(y) + [None]*beta
    def sub(u, v): return [p if p == q else None for p, q in zip(u, v)]
    codes = {code(t) for t in range(inst.d)}
    words = [tuple((w >> (b-1-k)) & 1 for k in range(b)) for w in range(2 ** b)]
    for x in rng:                                               # P3
        for y in rng:
            for w in words:
                if w in codes: continue
                clausepat(a3(x,y), lambda a, w=w: 1 - w[dec[a][2]])
    for t in range(inst.d):
        for u in range(inst.d):
            if (t,u) not in inst.Rh:                            # P4
                for x in range(N-1):
                    for y in rng:
                        clausepat(sub(gx(x), gx(x+1)) + gx(y) + [None]*beta,
                          lambda a, x=x, t=t, u=u: 1 - (code(t) if dec[a][0] == x else code(u))[dec[a][2]])
            if (t,u) not in inst.Rv and MUT != 'noP5':           # P5
                for x in rng:
                    for y in range(N-1):
                        clausepat(gx(x) + sub(gx(y), gx(y+1)) + [None]*beta,
                          lambda a, y=y, t=t, u=u: 1 - (code(t) if dec[a][1] == y else code(u))[dec[a][2]])
    return fam, AB, J

def to_paper_string(p, inst, AB, J):
    """the coordinate bijection e: Lean coordinate -> paper string position"""
    addr, blks = p; n, beta, b = inst.n, inst.beta, inst.b
    A = dict(zip(AB, addr)); s = []
    for i in range(n): s.append(A[('x',i)])
    for i in range(n): s.append(A[('y',i)])
    for j in range(beta): s.append(A[('k', beta-1-j)])          # paper kstr is MSB first
    B = dict(zip(J, blks))
    for idx in range(4*b):                                      # paper blk(px,py,k)=(2px+py)b+k
        px, py, k = (idx // b) // 2, (idx // b) % 2, idx % b
        s.extend(B[(px,py,k)])
    return ''.join('*' if c is None else str(c) for c in s)

if __name__ == '__main__':
    seed, cnt, n, maxd = map(int, sys.argv[1:5]); rng = random.Random(seed)
    for it in range(cnt):
        inst = P.rand_inst(rng, n, maxd)
        lf, AB, J = lean_family(inst)
        S = {to_paper_string(p, inst, AB, J) for p in lf}
        assert len(S) == len(lf)
        sem = P.family_semantic(inst); lang, nst = P.nfa_language(inst)
        assert S == sem, ('lean family != paper semantic family', len(S), len(sem))
        assert S == lang, ('lean family != NFA language', len(S), len(lang))
        print(f'n={n} d={inst.d} b={inst.b} m={inst.m} |F|={len(S)} NFA states={nst}: Lean family == L(NFA) == paper family', flush=True)
    print(f'OK: {cnt} instances')
