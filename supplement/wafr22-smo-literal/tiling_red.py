"""
From-scratch implementation of the tiling reduction to SSO / intersection-semantics PFDM-DEC.

Filter F(T,H,Vr,t0,n) is a union of N+1 partial DFAs (N=2n): a type tracker TT and
memories Mem_r (r=1..N).  All components share one 'pattern' automaton on the
post-address part; they differ only in what they remember and which answer symbol
they survive.

Symbols (strings):
  '0','1'                 address bits
  ('s',r)                 bit query sigma_r, r=1..N
  ('th',t)                theta_t        entry to Theta_{x,t}
  ('la',d,a)              lambda^d_a     entry to Lambda^d_{x,a}
  ('ka',d,b)              kappa^d_b      entry to Conf^d_{x,b}
  ('OL',d) ('OS',d)       entries to OkL^d_x, OkS^d_x
  'nat'                   the choice symbol (natural sign)
  ('mu',d)                move in direction d in {'h','v'}
  ('pi',d,b)              test symbol pi^d_b
  'inv'                   the L/S test (inverted question mark)
  '?'                     type query
  'rho'                   'is Theta' query
Colours:
  ('d',j) j=0..N, 'e', ('b',0),('b',1), ('eta',Z), 'w0','w1', 'bL','bS'
"""
import itertools

DIRS = ('h', 'v')


class Inst:
    def __init__(self, T, H, Vr, t0, n):
        self.T = list(T); self.H = set(H); self.Vr = set(Vr); self.t0 = t0; self.n = n
        self.N = 2 * n
        self.R = {'h': self.H, 'v': self.Vr}

    # -------- grid helpers (x is a tuple of N bits; column = x[:n] MSB first; row = x[n:])
    def inc(self, x, d):
        n = self.n
        part = list(x[:n]) if d == 'h' else list(x[n:])
        if all(part):
            return None
        i = len(part) - 1
        while part[i] == 1:
            part[i] = 0; i -= 1
        part[i] = 1
        return tuple(part) + tuple(x[n:]) if d == 'h' else tuple(x[:n]) + tuple(part)

    def cells(self):
        return list(itertools.product((0, 1), repeat=self.N))

    def symbols(self):
        Y = ['0', '1'] + [('s', r) for r in range(1, self.N + 1)]
        Y += [('th', t) for t in self.T]
        Y += [('la', d, a) for d in DIRS for a in self.T]
        Y += [('ka', d, b) for d in DIRS for b in self.T]
        Y += [('OL', d) for d in DIRS] + [('OS', d) for d in DIRS]
        Y += ['nat'] + [('mu', d) for d in DIRS] + [('pi', d, b) for d in DIRS for b in self.T]
        Y += ['inv', '?', 'rho']
        return Y


# ---------------------------------------------------------------------------
# pattern automaton (post-address).  A pattern state is a tuple; 'member type'
# is what the corresponding member answers to '?'.
#  ('addr',)                      after the full address
#  ('mem', Z)                     after an entry symbol Z
#  ('der5', d, a)                 x theta_a mu_d  -> behaves like Lambda^d_a (of cell x+d)
#  ('der6', d, a, b)              x lambda^d_a pi^d_b
#  ('der7', d, c, b)              x theta_c pi^d_b
#  ('arr1',) ('arr2',d) ('arr3L',d,b) ('arr3S',d,b)
def member_type(I, p):
    """type label answered on '?' (and used for rho); None if '?' not answered."""
    k = p[0]
    if k == 'mem':
        Z = p[1]
        return Z  # e.g. ('th',t), ('la',d,a), ('ka',d,b), ('OL',d), ('OS',d)
    if k == 'der5':
        _, d, a = p
        return ('la', d, a)
    if k == 'der6':
        _, d, a, b = p
        return ('ka', d, b) if (a, b) not in I.R[d] else ('OL', d)
    if k == 'der7':
        _, d, c, b = p
        return ('ka', d, b) if c == b else ('OS', d)
    return None


def pattern_step(I, p, y):
    """next pattern state on non-answer symbol y, or None."""
    k = p[0]
    if k == 'addr':
        if isinstance(y, tuple) and y[0] in ('th', 'la', 'ka', 'OL', 'OS'):
            return ('mem', y)
        if y == 'nat':
            return ('arr1',)
        return None
    if k == 'mem':
        Z = p[1]
        if Z[0] == 'th':
            c = Z[1]
            if isinstance(y, tuple) and y[0] == 'mu':
                return ('der5', y[1], c)
            if isinstance(y, tuple) and y[0] == 'pi':
                return ('der7', y[1], c, y[2])
        if Z[0] == 'la':
            d, a = Z[1], Z[2]
            if isinstance(y, tuple) and y[0] == 'pi' and y[1] == d:
                return ('der6', d, a, y[2])
        return None
    if k == 'arr1':
        if isinstance(y, tuple) and y[0] == 'mu':
            return ('arr2', y[1])
        if isinstance(y, tuple) and y[0] == 'pi':
            return ('arr3S', y[1], y[2])
        return None
    if k == 'arr2':
        d = p[1]
        if isinstance(y, tuple) and y[0] == 'pi' and y[1] == d:
            return ('arr3L', d, y[2])
        return None
    return None


def moves_cell(p):
    """direction by which the current cell differs from the address read, or None"""
    if p[0] == 'der5':
        return p[1]
    if p[0] in ('arr2', 'arr3L'):
        return p[1]
    return None


def build_filter(I):
    """Return (V, V0, Y, delta(dict (v,y)->set), colour(dict v->set))."""
    N, n = I.N, I.n
    Y = I.symbols()
    # component state: ('TT', phase, data) or ('M', r, phase, data)
    # During address reading phase=('a', j, bits_so_far) -- we store the full prefix for
    # simplicity (this is an explicit finite object; the component is still a DFA whose
    # relevant information is finite, the prefix is only used to compute the remembered
    # facts).  To keep the filter polynomial we store only the facts each component needs.
    # TT needs: is-zero flag, overflow_h, overflow_v (computed at end).  Mem_r needs x_r,
    # inc_h bit, inc_v bit, overflow flags.  We compute these facts from the prefix but
    # then key the state only by the facts (so the explicit filter has poly size).
    delta = {}
    colour = {}
    V0 = []

    def tt_addr_key(prefix):
        j = len(prefix)
        z = all(b == 0 for b in prefix)
        col = prefix[:n]; row = prefix[n:]
        # partial AND of column bits read so far and of row bits read so far
        return ('TT', 'a', j, z, all(col), all(row))

    def mem_addr_key(r, prefix):
        j = len(prefix)
        col = prefix[:n]; row = prefix[n:]
        if j < r:
            return ('M', r, 'a', j, all(col), all(row))
        xr = prefix[r - 1]
        if r <= n:
            # carry into position r for 'h' = AND of column bits after r (read so far)
            after = prefix[r:n]
        else:
            after = prefix[r:N]
        return ('M', r, 'a', j, all(col), all(row), xr, all(after))

    # We build by exploring prefixes of the address (2^N of them, fine for tiny n) and
    # then the pattern part.  States are deduplicated by key, so the filter has the size
    # of the poly-size automaton.
    def finalize_facts_mem(r, prefix):
        x = tuple(prefix)
        xr = x[r - 1]
        xh = I.inc(x, 'h'); xv = I.inc(x, 'v')
        ih = xh[r - 1] if xh is not None else None
        iv = xv[r - 1] if xv is not None else None
        return (xr, ih, iv, xh is None, xv is None)

    # --- address part, explicit BFS over prefixes
    for comp in ['TT'] + list(range(1, N + 1)):
        for j in range(N + 1):
            for prefix in itertools.product((0, 1), repeat=j):
                key = tt_addr_key(prefix) if comp == 'TT' else mem_addr_key(comp, prefix)
                if j < N:
                    colour[key] = {('d', j)}
                if j == 0:
                    if key not in V0:
                        V0.append(key)
                if j < N:
                    for a in (0, 1):
                        nxt = prefix + (a,)
                        if len(nxt) < N:
                            nk = tt_addr_key(nxt) if comp == 'TT' else mem_addr_key(comp, nxt)
                        else:
                            if comp == 'TT':
                                x = nxt
                                nk = ('TT', 'p', ('addr',), (all(b == 0 for b in x),
                                                             I.inc(x, 'h') is None,
                                                             I.inc(x, 'v') is None))
                            else:
                                nk = ('M', comp, 'p', ('addr',), finalize_facts_mem(comp, nxt))
                        delta.setdefault((key, str(a)), set()).add(nk)
                # sigma answers on address prefixes
                if comp != 'TT' and j < N and j >= comp:
                    delta.setdefault((key, ('s', comp)), set()).add(('ans', ('b', prefix[comp - 1])))
    # --- pattern part, BFS
    from collections import deque
    start = [k for k in list(delta.values()) for k in k]
    seen = set()
    dq = deque()
    for s in start:
        if s[0] in ('TT', 'M') and ((s[0] == 'TT' and s[1] == 'p') or (s[0] == 'M' and s[2] == 'p')):
            if s not in seen:
                seen.add(s); dq.append(s)
    while dq:
        s = dq.popleft()
        if s[0] == 'TT':
            _, _, p, facts = s
            iszero, ovh, ovv = facts
        else:
            _, r, _, p, facts = s
            xr, ih, iv, ovh, ovv = facts
        colour[s] = {('d', N)} if p == ('addr',) else {'e'}
        # non-answer moves
        for y in Y:
            if y in ('0', '1') or (isinstance(y, tuple) and y[0] == 's') or y in ('inv', '?', 'rho'):
                continue
            q = pattern_step(I, p, y)
            if q is None:
                continue
            if isinstance(y, tuple) and y[0] == 'mu':
                if (y[1] == 'h' and ovh) or (y[1] == 'v' and ovv):
                    continue  # overflow: every component dies
            ns = ('TT', 'p', q, facts) if s[0] == 'TT' else ('M', r, 'p', q, facts)
            delta.setdefault((s, y), set()).add(ns)
            if ns not in seen:
                seen.add(ns); dq.append(ns)
        # answers
        if s[0] == 'M':
            if p == ('addr',) or p[0] in ('mem', 'der5', 'der6', 'der7', 'arr1', 'arr2', 'arr3L', 'arr3S'):
                d = moves_cell(p)
                bit = xr if d is None else (ih if d == 'h' else iv)
                if bit is not None:
                    delta.setdefault((s, ('s', r)), set()).add(('ans', ('b', bit)))
        else:
            mt = member_type(I, p)
            if mt is not None:
                delta.setdefault((s, '?'), set()).add(('ans', ('eta', mt)))
                delta.setdefault((s, 'rho'), set()).add(('ans', 'w1' if mt[0] == 'th' else 'w0'))
            if p == ('arr1',):
                delta.setdefault((s, 'rho'), set()).add(('ans', 'w1'))
                if iszero:
                    delta.setdefault((s, '?'), set()).add(('ans', ('eta', ('th', I.t0))))
            if p[0] == 'arr3L':
                delta.setdefault((s, 'inv'), set()).add(('ans', 'bL'))
            if p[0] == 'arr3S':
                delta.setdefault((s, 'inv'), set()).add(('ans', 'bS'))
    for (s, y), ts in delta.items():
        for t in ts:
            if t[0] == 'ans':
                colour[t] = {t[1]}
    Vset = set(colour)
    return Vset, V0, Y, delta, colour


def expected_k(I):
    m = len(I.T)
    return (2 ** (I.N + 1) - 1) + 2 ** I.N * (5 * m + 4) + (5 * m + 10)
