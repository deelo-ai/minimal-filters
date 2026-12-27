"""Relational (cover) greedy upper bound for PFDM.

Builds a complete single-output DFA M on the fly over the info states of F.  The
invariant is the set P of pairs (S, q) that are reachable in the synchronous product of
D (the determinisation, explored lazily) and the partial DFA M built so far, closed under
the transitions of M that are already defined.  Each state q keeps mask[q], the AND of
the colour masks of the info states paired with it; the invariant mask[q] != 0 means q
has a common admissible colour.  A *decision* defines an undefined transition q -a-> t,
either to an existing state t or to a fresh one; it is accepted only if propagating all
new pairs keeps every mask nonzero (otherwise it is undone).  When no undefined
transition (q, a) is needed by a pair (S, q) with post_a(S) nonempty, P is closed and M
(completed by self-loops, out(q) = any colour in mask[q]) is a valid simulator
(proof.md, Proposition 10).  The greedy can fail (every choice, fresh included,
conflicts); it then restarts with another random order, and returns None if all
restarts fail.  The caller re-verifies every returned csDFA."""
import random
import time
from collections import deque


def cover_greedy(reg, A, deadline=None, restarts=8, seed=0, cap=None, free=None, adj=None):
    rng = random.Random(seed)
    best = None
    for rr in range(restarts):
        if deadline is not None and time.perf_counter() > deadline:
            break
        r = _one(reg, A, rng, rr, deadline, cap if best is None else len(best[0]) - 1, free, adj)
        if r is not None and (best is None or len(r[0]) < len(best[0])):
            best = r
    return best


def _one(reg, A, rng, rr, deadline, cap, free, adj, bestfit=True):
    succ = reg.succ
    cm = reg.cmask
    trans = []          # trans[q][a] = t or -1
    mask = []
    members = []        # members[q] = list of S with (S,q) in P
    mbits = []          # bitset of members[q] (for the incompatibility test)
    P = set()
    pending = deque()   # (q, a) with some (S,q) in P, post_a(S) != {} and trans undefined
    queued = set()

    def new_state():
        trans.append([-1] * A)
        mask.append(-1)  # all colours
        members.append([])
        mbits.append(0)
        return len(trans) - 1

    def propagate(pairs, log):
        """add pairs (S,q) and close under defined transitions; False on conflict."""
        stack = list(pairs)
        while stack:
            S, q = stack.pop()
            if (S, q) in P:
                continue
            if free is not None and free[S]:
                continue  # unconstrained info state: its future imposes nothing (Lemma 6)
            m = mask[q] & cm[S]
            if m == 0:
                return False
            if adj is not None and S < len(adj) and adj[S] & mbits[q]:
                return False  # S is incompatible with a member of q: doomed (Lemma 3)
            log.append((S, q, mask[q]))
            P.add((S, q))
            members[q].append(S)
            mbits[q] |= 1 << S
            mask[q] = m
            d = succ(S)
            for a in range(A):
                t = d[a]
                if t < 0:
                    continue
                if trans[q][a] >= 0:
                    stack.append((t, trans[q][a]))
                elif (q, a) not in queued:
                    queued.add((q, a))
                    pending.append((q, a))
                    log.append(("Q", q, a))
        return True

    def undo(log):
        for e in reversed(log):
            if e[0] == "Q":
                queued.discard((e[1], e[2]))
            else:
                S, q, old = e
                P.discard((S, q))
                members[q].pop()
                mbits[q] &= ~(1 << S)
                mask[q] = old
        # stale pending entries are skipped when popped (queued test)

    q0 = new_state()
    if not propagate([(0, q0)], []):
        return None
    order_bias = rr  # 0: prefer most recently created / 1: oldest / >1: random
    while pending:
        if deadline is not None and time.perf_counter() > deadline:
            return None
        q, a = pending.popleft()
        if (q, a) not in queued or trans[q][a] >= 0:
            continue
        targets = []
        for S in members[q]:
            t = succ(S)[a]
            if t >= 0:
                targets.append(t)
        cands = list(range(len(trans)))
        if order_bias == 1:
            pass
        elif order_bias == 0:
            cands.reverse()
        else:
            rng.shuffle(cands)
        # cheap filter: the target state must have a colour in common with all targets
        need = -1
        for t in targets:
            need &= cm[t]
        ok = False
        bestc, bestcost = None, None
        for c in cands:
            if mask[c] & need == 0:
                continue
            trans[q][a] = c
            log = []
            good = propagate([(t, c) for t in targets], log)
            cost = len(log)
            undo(log)
            trans[q][a] = -1
            if good and (bestcost is None or cost < bestcost):
                bestc, bestcost = c, cost
                if cost == 0 or not bestfit:
                    break
        if bestc is not None:
            trans[q][a] = bestc
            ok = propagate([(t, bestc) for t in targets], [])
            assert ok
        if not ok:
            if cap is not None and len(trans) >= cap:
                return None
            c = new_state()
            trans[q][a] = c
            log = []
            if not propagate([(t, c) for t in targets], log):
                return None
        queued.discard((q, a))
    out = [((m & -m).bit_length() - 1) if m != -1 else 0 for m in mask]
    delta = [[t if t >= 0 else q for t in row] for q, row in enumerate(trans)]
    return delta, out
