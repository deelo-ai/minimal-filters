"""Polynomial-time CERTIFICATE CHECKER for Theorem V (round-3 revision, track rev-polyk), written from
scratch, with its own deterministic Schreier-Sims.  Three tests per (world, D) pair:
  (C) completeness: every BFS refutation word w is turned into a certificate (survivor, SCC path,
      h_l = action of u_l q_{alpha_l} on Omega_l) and the checker must ACCEPT it;
  (S) soundness: random certificates (h_l random products of the Lemma-4 generators, plus random
      NON-members of H_l) are checked; every accepted one must come with BFS saying 'not a simulator',
      and is turned into an explicit refuting word (pumped killing probes + h-word + r_alpha^{-1}
      word + p_alpha + z) which is simulated directly and must refute D.
  (L) structural Lemma 4 assertions (totality/bijectivity of fibre maps) are checked along the way.
Usage: python3 certcheck.py SEED N MODE   (MODE in rev, oneway, perm)"""
import sys, random, os
DMODE = os.environ.get('DMODE', 'random')
ABL = os.environ.get('ABL', 'none')   # 'nomember': skip the Schreier-Sims membership test (ablation)
from math import gcd
from world import random_world, info_automaton, check_sim
from structref import base_graph, sccs, killable
from test_structref import oneway_world

# ---------------- permutations on range(m): tuple p, p[i] = image of i ----------------
def mul(p, s):            # first p, then s
    return tuple(s[x] for x in p)
def inv(p):
    r = [0]*len(p)
    for i, x in enumerate(p): r[x] = i
    return tuple(r)

class BSGS:
    """deterministic Schreier-Sims (Sims 1970; iterative form as in Holt-Eick-O'Brien, Handbook of
    CGT, alg. SCHREIERSIMS).  pool = strong generators; level i uses those fixing B[:i] pointwise."""
    def __init__(self, m, gens):
        self.m = m; self.id = tuple(range(m)); self.B = []; self.pool = []; self.T = []
        for g in gens:
            if g != self.id: self._push(g)
        i = len(self.B) - 1
        while i >= 0:
            self._orbit(i)
            again = False
            gi = self._gens(i); T = self.T[i]
            for p in list(T):
                for s in gi:
                    sg = mul(mul(T[p], s), inv(T[s[p]]))
                    if sg == self.id: continue
                    r, j = self.sift(sg, i + 1)
                    if r != self.id:
                        self._push(r)
                        for k in range(i + 1, len(self.B)): self._orbit(k)
                        i = j; again = True; break
                if again: break
            if not again: i -= 1
        for k in range(len(self.B)): self._orbit(k)
    def _push(self, g):
        self.pool.append(g)
        if all(g[b] == b for b in self.B):
            self.B.append(next(x for x in range(self.m) if g[x] != x)); self.T.append({})
    def _gens(self, i):
        return [g for g in self.pool if all(g[b] == b for b in self.B[:i])]
    def _orbit(self, i):
        b = self.B[i]; T = {b: self.id}; st = [b]; gi = self._gens(i)
        while st:
            p = st.pop()
            for s in gi:
                q = s[p]
                if q not in T: T[q] = mul(T[p], s); st.append(q)
        self.T[i] = T
    def sift(self, g, start=0):
        for i in range(start, len(self.B)):
            x = g[self.B[i]]
            if x not in self.T[i]: return g, i
            g = mul(g, inv(self.T[i][x]))
        return g, len(self.B)
    def contains(self, g):
        r, _ = self.sift(g)
        return r == self.id
    def order(self):
        o = 1
        for T in self.T: o *= len(T)
        return o

# ---------------- world helpers ----------------
def run(delta, word, x):
    for z in word:
        if x is None or x not in delta[z]: return None
        x = delta[z][x]
    return x

class Base:
    def __init__(self, W, Dt, x, q0=0):
        self.W = W; self.delta = W['delta']; self.L = len(self.delta)
        self.nodes, self.E = base_graph(W, Dt, x, q0)
        self.comp = sccs(len(self.nodes), self.E, self.L)
    def kill(self, beta, b):
        return killable(self.W, self.E, self.comp, beta, b, self.L)
    def scc_data(self, beta, T):
        """BFS trees p (beta->alpha), q (alpha->beta) inside SCC; Omega_alpha by pair BFS; generators."""
        E, comp, L, delta = self.E, self.comp, self.L, self.delta
        C = comp[beta]; mem = [v for v in range(len(self.nodes)) if comp[v] == C]
        p = {beta: []}; order = [beta]; k = 0
        while k < len(order):
            u = order[k]; k += 1
            for z in range(L):
                v = E.get((u, z))
                if v is not None and comp[v] == C and v not in p: p[v] = p[u] + [z]; order.append(v)
        radj = {}
        for (u, z), v in E.items():
            if comp[u] == C and comp[v] == C: radj.setdefault(v, []).append((u, z))
        q = {beta: []}; order = [beta]; k = 0
        while k < len(order):
            v = order[k]; k += 1
            for (u, z) in radj.get(v, []):
                if u not in q: q[u] = [z] + q[v]; order.append(u)
        assert p[beta] == [] and q[beta] == []          # p_beta = q_beta = epsilon (fix from review)
        Om = {v: set() for v in mem}
        st = [(beta, t) for t in T]; seen = set(st)
        while st:
            u, x = st.pop(); Om[u].add(x)
            for z in range(L):
                v = E.get((u, z))
                if v is None or comp[v] != C: continue
                assert x in delta[z], 'Lemma 4(i) violated: unkillable token dies inside SCC'
                y = (v, delta[z][x])
                if y not in seen: seen.add(y); st.append(y)
        sizes = {len(Om[v]) for v in mem}
        assert len(sizes) == 1, 'Lemma 4(ii) violated: |Omega_alpha| not constant'
        Omega = sorted(Om[beta]); ix = {x: i for i, x in enumerate(Omega)}
        def perm(word):
            im = [run(delta, word, x) for x in Omega]
            assert all(y is not None and y in ix for y in im), 'closed walk not total on Omega'
            pr = tuple(ix[y] for y in im); assert len(set(pr)) == len(pr)
            return pr
        gwords = []
        for u in mem:
            for z in range(L):
                v = E.get((u, z))
                if v is not None and comp[v] == C: gwords.append(p[u] + [z] + q[v])
            gwords.append(p[u] + q[u])
        gens = [perm(w) for w in gwords]
        for u in mem:   # q_alpha must be a bijection Omega_alpha -> Omega_beta
            im = {run(delta, q[u], x) for x in Om[u]}
            assert im == set(Omega), 'Lemma 4(ii) violated: q_alpha not onto Omega_beta'
        return dict(mem=set(mem), p=p, q=q, Om=Om, Omega=Omega, ix=ix, gens=gens, gwords=gwords, perm=perm)

def verify(W, Dt, Dout, cert, q0=0):
    """cert = (x, [(beta, h, alpha, z_or_None), ...]); h a tuple-perm of Omega_beta (sorted order).
    Polynomial except Schreier-Sims (also polynomial).  Returns True iff certificate accepted."""
    x, phases = cert
    if x not in W['V0']: return False
    Bx = Base(W, Dt, x, q0); delta = W['delta']; col = W['col']
    A = set(W['V0']) - {x}
    if not phases or phases[0][0] != 0: return False
    for l, (beta, h, alpha, z) in enumerate(phases):
        T = sorted(b for b in A if not Bx.kill(beta, b))
        S = Bx.scc_data(beta, T)
        if alpha not in S['mem']: return False
        m = len(S['Omega'])
        if len(h) != m or sorted(h) != list(range(m)): return False
        if ABL != 'nomember' and not BSGS(m, S['gens']).contains(h): return False
        qa = {}                                      # inverse of q_alpha : Omega_alpha -> Omega_beta
        for y in S['Om'][alpha]: qa[run(delta, S['q'][alpha], y)] = y
        U = {qa[S['Omega'][h[S['ix'][t]]]] for t in T}
        last = (l == len(phases) - 1)
        if last:
            if z is not None: return False
            a, qd = Bx.nodes[alpha]
            Cset = set(col[a]).union(*[col[u] for u in U])
            return Dout[qd] not in Cset
        nb = Bx.E.get((alpha, z))
        if nb is None or nb != phases[l+1][0] or Bx.comp[nb] == Bx.comp[alpha]: return False
        A = {delta[z][u] for u in U if u in delta[z]}
    return False

def extract(W, Dt, Dout, w, q0=0):
    """completeness direction of Theorem V: certificate from a refuting word w."""
    delta = W['delta']
    xs = [x for x in W['V0'] if run(delta, w, x) is not None]
    certs = []
    for x in xs:
        Bx = Base(W, Dt, x, q0); comp = Bx.comp
        node = 0; seq = [0]
        for z in w: node = Bx.E[(node, z)]; seq.append(node)
        phases = []; alive = {b: b for b in W['V0'] if b != x}   # token -> position (None = dead)
        i = 0
        while True:
            beta = seq[i]; j = i
            while j + 1 < len(seq) and comp[seq[j+1]] == comp[beta]: j += 1
            pos = {t: p for t, p in alive.items() if p is not None}
            T = sorted(p for p in pos.values() if not Bx.kill(beta, p))
            S = Bx.scc_data(beta, T)
            for t in alive:                   # tokens killed by the inserted pumped probes (word w*)
                if alive[t] is not None and alive[t] not in T: alive[t] = None
            u = w[i:j]; alpha = seq[j]
            h = S['perm'](u + S['q'][alpha])
            for t in alive:
                if alive[t] is not None: alive[t] = run(delta, u, alive[t])
            if j == len(w):
                phases.append((beta, h, alpha, None)); break
            z = w[j]; phases.append((beta, h, alpha, z))
            for t in alive:
                if alive[t] is not None: alive[t] = run(delta, [z], alive[t])
            i = j + 1
        certs.append((x, phases))
    return certs

def pump_len(delta, g, n):
    """exponent M (multiple of all periods, >= n) so that g^M is idempotent on all of V."""
    lcm = 1
    for b in range(n):
        y = run(delta, g, b); k = 1
        while y is not None and y != b and k <= n:
            y = run(delta, g, y); k += 1
        if y == b: lcm = lcm * k // gcd(lcm, k)
    return lcm * ((n + lcm - 1) // lcm)

def kill_walk(Bx, beta, b):
    """closed walk at beta (inside SCC) killing b: pair-graph BFS, then return to beta via q."""
    E, comp, L, delta = Bx.E, Bx.comp, Bx.L, Bx.delta; C = comp[beta]
    par = {(beta, b): None}; st = [(beta, b)]; k = 0
    while k < len(st):
        u, y = st[k]; k += 1
        for z in range(L):
            v = E.get((u, z))
            if v is None or comp[v] != C: continue
            if y not in delta[z]:
                w = [z]; s = (u, y)
                while par[s] is not None: s, zz = par[s]; w.append(zz)
                return w[::-1], v
            ny = (v, delta[z][y])
            if ny not in par: par[ny] = ((u, y), z); st.append(ny)
    return None

def build_word(W, Dt, cert, hwords, q0=0):
    """soundness direction: explicit word from a certificate whose h_l are given as generator words."""
    x, phases = cert; delta = W['delta']; n = W['n']
    Bx = Base(W, Dt, x, q0); word = []
    def qpath_to_beta(v, beta):
        S = Bx.scc_data(beta, []); return S['q'][v]
    for l, (beta, h, alpha, z) in enumerate(phases):
        # kill every killable live token (token positions computed by direct simulation of word)
        while True:
            live = [run(delta, word, b) for b in W['V0'] if b != x]
            kb = [p for p in live if p is not None and Bx.kill(beta, p)]
            if not kb: break
            kw, v = kill_walk(Bx, beta, kb[0])
            g = kw + qpath_to_beta(v, beta)
            word += g * pump_len(delta, g, n)
        live = sorted(p for p in (run(delta, word, b) for b in W['V0'] if b != x) if p is not None)
        S = Bx.scc_data(beta, live)
        r = S['perm'](S['p'][alpha] + S['q'][alpha]); o = 1; rr = r
        while rr != tuple(range(len(r))): rr = mul(rr, r); o += 1
        word += hwords[l] + (S['p'][alpha] + S['q'][alpha]) * (o - 1) + S['p'][alpha]
        if z is not None: word.append(z)
    return word

def refutes(W, Dt, Dout, w, q0=0):
    delta = W['delta']; q = q0
    for z in w: q = Dt[q][z]
    I = [run(delta, w, b) for b in W['V0']]; I = [p for p in I if p is not None]
    if not I: return False
    return Dout[q] not in set().union(*[W['col'][p] for p in I])

def random_cert(W, Dt, rng, q0=0, nonmember=False):
    x = rng.choice(W['V0']); Bx = Base(W, Dt, x, q0); delta = W['delta']
    A = set(W['V0']) - {x}; beta = 0; phases = []; hwords = []
    for _ in range(8):
        T = sorted(b for b in A if not Bx.kill(beta, b))
        S = Bx.scc_data(beta, T); m = len(S['Omega'])
        hw = []; h = tuple(range(m))
        for _ in range(rng.randint(0, 6)):
            gi = rng.randrange(len(S['gens'])); hw += S['gwords'][gi]; h = mul(h, S['gens'][gi])
        if nonmember and m >= 2 and rng.random() < .5:
            h = tuple(rng.sample(range(m), m)); hw = None
        alpha = rng.choice(sorted(S['mem']))
        exits = [(z, Bx.E[(alpha, z)]) for z in range(Bx.L)
                 if (alpha, z) in Bx.E and Bx.comp[Bx.E[(alpha, z)]] != Bx.comp[beta]]
        if not exits or rng.random() < .3:
            phases.append((beta, h, alpha, None)); hwords.append(hw); break
        z, nb = rng.choice(exits); phases.append((beta, h, alpha, z)); hwords.append(hw)
        qa = {}
        for y in S['Om'][alpha]: qa[run(delta, S['q'][alpha], y)] = y
        U = {qa[S['Omega'][h[S['ix'][t]]]] for t in T}
        A = {delta[z][u] for u in U if u in delta[z]}; beta = nb
    else:
        return None, None
    return (x, phases), hwords

def perm_world(rng, n, L, holes, ncol, nstart):
    delta = []
    for _ in range(L):
        img = list(range(n)); rng.shuffle(img); d = dict(enumerate(img))
        for _ in range(rng.randint(0, holes)): d.pop(rng.randrange(n), None)
        delta.append(d)
    col = [frozenset({rng.randrange(ncol)}) for _ in range(n)]
    return dict(n=n, delta=delta, inv=None, col=col, V0=rng.sample(range(n), nstart), ncol=ncol)

def main(seed, N, mode):
    rng = random.Random(seed)
    st = dict(pairs=0, nonsim=0, comp_certs=0, comp_fail=0, rand_certs=0, rand_acc=0, sound_fail=0,
              word_fail=0, word_checked=0, nonmember_tried=0, maxorder=1)
    for it in range(N):
        n = rng.randint(4, 10)
        if mode == 'rev':
            W = random_world(rng, n, rng.randint(1, 3), rng.randint(0, 1), rng.choice([.7, .9, 1.0]),
                             rng.choice([2, 3]), rng.randint(2, min(5, n)), multicol=0.15)
        elif mode == 'oneway':
            W = oneway_world(rng, n, rng.randint(2, 3), rng.choice([.7, .9, 1.0]), rng.choice([2, 3]),
                             rng.randint(2, min(5, n)))
        else:
            W = perm_world(rng, n, rng.randint(2, 3), 2, rng.choice([2, 3]), rng.randint(2, min(6, n)))
        k = rng.randint(1, 4); L = len(W['delta'])
        Dt = [[rng.randrange(k) for _ in range(L)] for _ in range(k)]
        Dout = [rng.randrange(W['ncol']) for _ in range(k)]
        if DMODE == 'sat':      # D = SAT-optimal simulator, or (prob .3) a one-entry mutant of it
            from satmin import solve_k
            sts, tr, C = info_automaton(W)
            if len(sts) > 300: continue
            D = None
            for kk in range(1, 6):
                okk, mdl = solve_k(W, sts, tr, C, kk, 'gen', True)
                if okk: D = mdl; break
            if D is None: continue
            Dt, Dout = [row[:] for row in D[0]], D[1][:]
            if rng.random() < .3:
                Dt[rng.randrange(len(Dt))][rng.randrange(L)] = rng.randrange(len(Dt))
        ok, wit = check_sim(W, Dt, Dout); st['pairs'] += 1
        if not ok:
            st['nonsim'] += 1
            for c in extract(W, Dt, Dout, wit):
                st['comp_certs'] += 1
                if not verify(W, Dt, Dout, c):
                    st['comp_fail'] += 1; print('COMPLETENESS FAIL', W, Dt, Dout, wit, flush=True)
        for _ in range(6):
            nm = rng.random() < .3
            c, hw = random_cert(W, Dt, rng, nonmember=nm)
            if c is None: continue
            st['rand_certs'] += 1; st['nonmember_tried'] += int(any(x is None for x in hw))
            if verify(W, Dt, Dout, c):
                st['rand_acc'] += 1
                if ok: st['sound_fail'] += 1; print('SOUNDNESS FAIL', W, Dt, Dout, c, flush=True)
                if all(x is not None for x in hw):
                    w = build_word(W, Dt, c, hw); st['word_checked'] += 1
                    if not refutes(W, Dt, Dout, w):
                        st['word_fail'] += 1; print('WORD FAIL', W, Dt, Dout, c, flush=True)
        # largest holonomy group seen at the root SCC of the first survivor
        Bx = Base(W, Dt, W['V0'][0]); T = sorted(b for b in W['V0'][1:] if not Bx.kill(0, b))
        S = Bx.scc_data(0, T)
        if S['Omega']: st['maxorder'] = max(st['maxorder'], BSGS(len(S['Omega']), S['gens']).order())
    print(mode, seed, N, st, flush=True)

if __name__ == '__main__':
    main(int(sys.argv[1]), int(sys.argv[2]), sys.argv[3])
