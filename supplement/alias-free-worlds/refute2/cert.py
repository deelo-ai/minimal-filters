"""Refuter 2: independent implementation of Theorem V's canonical-certificate search,
compared against brute force on the FULL profile: for each D-state q, the antichain of
minimal achievable answer-unions C(w) (w reaching q with I(w) nonempty).
Theorem V (soundness+completeness+maximal killing) implies these antichains coincide.
Also asserts the structural claims of Lemma 4(ii) (generators total & injective on Omega,
Omega_alpha of constant size, q_alpha bijective Omega_alpha -> Omega_beta).

Usage: python3 cert.py SEED NWORLDS MODE   MODE in inj, rev, perm, permhole, revperm, chain
"""
import sys, random, signal, os
ABL = os.environ.get('ABL','')
from collections import deque

sys.setrecursionlimit(100000)

class Skip(Exception):
    pass

def rand_pinj(rng, n, dens):
    dom = [v for v in range(n) if rng.random() < dens]
    img = rng.sample(range(n), len(dom))
    return dict(zip(dom, img))

def gen_world(rng, mode):
    n = rng.randint(3, 9)
    delta = []
    if mode == 'inj':
        for _ in range(rng.randint(2, 4)):
            delta.append(rand_pinj(rng, n, rng.choice([0.5, 0.8, 0.9, 1.0])))
    elif mode == 'perm':
        for _ in range(rng.randint(2, 3)):
            delta.append(rand_pinj(rng, n, 1.0))
    elif mode == 'permhole':
        for _ in range(rng.randint(2, 3)):
            d = rand_pinj(rng, n, 1.0)
            for _ in range(rng.randint(0, 2)):
                if d: d.pop(rng.choice(list(d)))
            delta.append(d)
    elif mode == 'rev':
        for _ in range(rng.randint(1, 2)):
            d = rand_pinj(rng, n, rng.choice([0.6, 0.8, 1.0]))
            delta.append(d); delta.append({b: a for a, b in d.items()})
    elif mode == 'revperm':
        for _ in range(rng.randint(1, 2)):
            d = rand_pinj(rng, n, 1.0)
            if rng.random() < 0.5 and d: d.pop(rng.choice(list(d)))
            delta.append(d); delta.append({b: a for a, b in d.items()})
    elif mode == 'big':
        n = rng.randint(8, 11)
        for _ in range(rng.randint(2, 3)):
            d = rand_pinj(rng, n, 1.0)
            for _ in range(rng.randint(0, 2)):
                if d: d.pop(rng.choice(list(d)))
            delta.append(d)
    elif mode == 'chain':
        # layered: letters mostly permute within blocks, one letter moves block i -> i+1
        nb = rng.randint(2, 3); bs = max(2, n // nb); n = nb * bs
        for _ in range(2):
            d = {}
            for b in range(nb):
                perm = list(range(bs)); rng.shuffle(perm)
                for i in range(bs):
                    if rng.random() < 0.9: d[b * bs + i] = b * bs + perm[i]
            delta.append(d)
        d = {}
        for b in range(nb - 1):
            perm = list(range(bs)); rng.shuffle(perm)
            for i in range(bs):
                if rng.random() < 0.85: d[b * bs + i] = (b + 1) * bs + perm[i]
        delta.append(d)
    ncol = rng.randint(2, 4)
    col = []
    for v in range(n):
        m = 0
        for c in range(ncol):
            if rng.random() < 0.4: m |= 1 << c
        if m == 0: m = 1 << rng.randrange(ncol)
        col.append(m)
    V0 = rng.sample(range(n), rng.randint(1, min(n, 7 if mode == 'big' else 6)))
    return n, delta, col, V0

def gen_D(rng, k, L):
    return [[rng.randrange(k) for _ in range(L)] for _ in range(k)]

def minimal(masks):
    ms = sorted(set(masks), key=lambda m: bin(m).count('1'))
    out = []
    for m in ms:
        if not any((o & m) == o for o in out): out.append(m)
    return frozenset(out)

def brute(n, delta, col, V0, t, k):
    L = len(delta)
    s0 = (0, frozenset(V0)); seen = {s0}; dq = deque([s0])
    prof = [[] for _ in range(k)]
    while dq:
        q, A = dq.popleft()
        if A:
            m = 0
            for a in A: m |= col[a]
            prof[q].append(m)
        for z in range(L):
            B = frozenset(delta[z][a] for a in A if a in delta[z])
            s = (t[q][z], B)
            if s not in seen:
                if len(seen) > 150000: raise Skip()
                seen.add(s); dq.append(s)
    return [minimal(p) for p in prof]

def run_word(delta, w, b):
    for z in w:
        if b is None or b not in delta[z]: return None
        b = delta[z][b]
    return b

def certificate(n, delta, col, V0, t, k, stats):
    L = len(delta)
    prof = [[] for _ in range(k)]
    for x in V0:
        # base automaton B_x
        st0 = (x, 0); idx = {st0: 0}; states = [st0]; dq = deque([st0])
        while dq:
            a, q = dq.popleft()
            for z in range(L):
                if a in delta[z]:
                    s = (delta[z][a], t[q][z])
                    if s not in idx: idx[s] = len(states); states.append(s); dq.append(s)
        N = len(states)
        succ = [[] for _ in range(N)]
        for i, (a, q) in enumerate(states):
            for z in range(L):
                if a in delta[z]:
                    succ[i].append((z, idx[(delta[z][a], t[q][z])]))
        # SCCs via Kosaraju (iterative)
        order = []; vis = [False] * N
        for s in range(N):
            if vis[s]: continue
            stack = [(s, 0)]; vis[s] = True
            while stack:
                v, i = stack.pop()
                if i < len(succ[v]):
                    stack.append((v, i + 1))
                    w = succ[v][i][1]
                    if not vis[w]: vis[w] = True; stack.append((w, 0))
                else: order.append(v)
        pred = [[] for _ in range(N)]
        for v in range(N):
            for z, w in succ[v]: pred[w].append((z, v))
        comp = [-1] * N; nc = 0
        for s in reversed(order):
            if comp[s] != -1: continue
            stack = [s]; comp[s] = nc
            while stack:
                v = stack.pop()
                for z, w in pred[v]:
                    if comp[w] == -1: comp[w] = nc; stack.append(w)
            nc += 1
        members = [[] for _ in range(nc)]
        for v in range(N): members[comp[v]].append(v)
        kill_cache = {}
        def killable(beta, b):
            key = (beta, b)
            if key in kill_cache: return kill_cache[key]
            C = comp[beta]
            if ABL == 'worldkill':
                a0 = states[beta][0]
                def wr(a, rev=False):
                    r = {a}; d = deque([a])
                    while d:
                        u = d.popleft()
                        for z in range(L):
                            if rev:
                                nb = [v for v in delta[z] if delta[z][v] == u]
                            else:
                                nb = [delta[z][u]] if u in delta[z] else []
                            for v in nb:
                                if v not in r: r.add(v); d.append(v)
                    return r
                W = wr(a0) & wr(a0, True)
                seen = {(a0, b)}; dq = deque([(a0, b)]); res = False
                while dq and not res:
                    a, p = dq.popleft()
                    for z in range(L):
                        if a not in delta[z] or delta[z][a] not in W: continue
                        if p not in delta[z]: res = True; break
                        s = (delta[z][a], delta[z][p])
                        if s not in seen: seen.add(s); dq.append(s)
                kill_cache[key] = res
                return res
            seen = {(beta, b)}; dq = deque([(beta, b)]); res = False
            while dq and not res:
                v, p = dq.popleft()
                for z, w in succ[v]:
                    if comp[w] != C: continue
                    if p not in delta[z]: res = True; break
                    s = (w, delta[z][p])
                    if s not in seen: seen.add(s); dq.append(s)
            kill_cache[key] = res
            return res
        memo = set()
        def process(beta, A):
            key = (beta, A)
            if key in memo: return
            memo.add(key)
            if len(memo) > 20000: raise Skip()
            C = comp[beta]
            T = tuple(sorted(b for b in A if not killable(beta, b)))
            # BFS tree inside S: p_alpha (beta -> alpha), q_alpha (alpha -> beta)
            p = {beta: []}; dq = deque([beta])
            while dq:
                v = dq.popleft()
                for z, w in succ[v]:
                    if comp[w] == C and w not in p: p[w] = p[v] + [z]; dq.append(w)
            qq = {beta: []}; dq = deque([beta])
            while dq:
                v = dq.popleft()
                for z, u in pred[v]:
                    if comp[u] == C and u not in qq: qq[u] = [z] + qq[v]; dq.append(u)
            assert set(p) == set(qq) == set(members[C])
            gens = []
            for a in members[C]:
                gens.append(p[a] + qq[a])
                for z, w in succ[a]:
                    if comp[w] == C: gens.append(p[a] + [z] + qq[w])
            # Omega = closure of T under generators; assert totality & injectivity
            Om = set(T); dq = deque(T)
            while dq:
                y = dq.popleft()
                for g in gens:
                    yy = run_word(delta, g, y)
                    if yy is None and ABL: raise Skip()
                    assert yy is not None, ("Lemma4: generator undefined on Omega", states[beta], T, y, g)
                    if yy not in Om: Om.add(yy); dq.append(yy)
            gm = []
            for g in gens:
                mp = {y: run_word(delta, g, y) for y in Om}
                if ABL and not (len(set(mp.values())) == len(Om) and set(mp.values()) == Om): raise Skip()
                assert len(set(mp.values())) == len(Om) and set(mp.values()) == Om, "Lemma4: not a perm"
                gm.append(mp)
            # orbit of tuple T under H
            orb = {T}; dq = deque([T])
            while dq:
                tp = dq.popleft()
                for mp in gm:
                    nt = tuple(mp[y] for y in tp)
                    if nt not in orb:
                        orb.add(nt); dq.append(nt)
                        if len(orb) > 30000: raise Skip()
            if ABL == 'nogroup': orb = {T}
            stats['maxorb'] = max(stats.get('maxorb', 0), len(orb))
            for a_i in members[C]:
                inv = {}
                for y in Om:
                    ya = run_word(delta, p[a_i], y)
                    yb = run_word(delta, qq[a_i], ya) if ya is not None else None
                    if yb is None and ABL: raise Skip()
                    assert yb is not None
                    inv[yb] = ya
                assert set(inv) == Om, "q_alpha not bijective onto Omega"
                a, q = states[a_i]
                exits = [(z, w) for z, w in succ[a_i] if comp[w] != C]
                Us = set()
                for tp in orb:
                    U = frozenset(inv[y] for y in tp)
                    Us.add(U)
                for U in Us:
                    m = col[a]
                    for u in U: m |= col[u]
                    prof[q].append(m)
                    for z, w in exits:
                        A2 = frozenset(delta[z][u] for u in U if u in delta[z])
                        process(w, A2)
        process(0, frozenset(v for v in V0 if v != x))
    return [minimal(pp) for pp in prof]

def main():
    seed, nw, mode = int(sys.argv[1]), int(sys.argv[2]), sys.argv[3]
    rng = random.Random(seed)
    tested = mism = skipped = 0; stats = {}
    for it in range(nw):
        n, delta, col, V0 = gen_world(rng, mode)
        for rep in range(4):
            k = rng.randint(1, 5)
            t = gen_D(rng, k, len(delta))
            def _h(*a): raise Skip()
            signal.signal(signal.SIGALRM, _h); signal.alarm(20)
            try:
                b = brute(n, delta, col, V0, t, k)
                c = certificate(n, delta, col, V0, t, k, stats)
            except Skip:
                signal.alarm(0); skipped += 1; continue
            signal.alarm(0)
            tested += 1
            if b != c:
                mism += 1
                print("MISMATCH", it, rep, n, delta, col, V0, t, b, c, flush=True)
    print(f"mode={mode} seed={seed} tested={tested} skipped={skipped} mismatches={mism} maxorbit={stats.get('maxorb')}", flush=True)

if __name__ == '__main__':
    main()
