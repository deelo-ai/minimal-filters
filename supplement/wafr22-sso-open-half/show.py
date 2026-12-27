import sys
from collections import defaultdict
from ssosolve import min_le
def hosts(F, G):
    # residents Q(u) via product BFS on (q,u)
    from collections import deque
    Q = defaultdict(set); seen = set()
    dq = deque((F['q0'], u) for u in G['init'])
    for x in dq: seen.add(x)
    while dq:
        q, u = dq.popleft(); Q[u].add(q)
        for a in range(F['L']):
            if (q, a) in F['d']:
                for v in G['E'].get((u, a), ()):
                    x = (F['d'][(q, a)], v)
                    if x not in seen: seen.add(x); dq.append(x)
    return Q
def show(F, G, st, let):
    inv = {v: k for k, v in st.items()}; linv = {v: k for k, v in let.items()}
    Q = hosts(F, G)
    for u in range(G['k']):
        print(u, 'col', G['col'][u], 'init' if u in G['init'] else '', 'Q=', sorted(map(str, (inv[q] for q in Q[u]))))
        for a in range(F['L']):
            if (u, a) in G['E']: print('    ', linv[a], '->', sorted(G['E'][(u, a)]))
