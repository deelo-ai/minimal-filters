"""Graph invariants of a region graph used by Theorem 1 (unique undirected beams)."""
import itertools


def invariants(g):
    R = [r["id"] for r in g["rooms"]]
    adj = {r: set() for r in R}
    for e in g["doors"]:
        if e["a"] != e["b"]:
            adj[e["a"]].add(e["b"]); adj[e["b"]].add(e["a"])
    pairs = {(min(a, b), max(a, b)) for a in R for b in adj[a]}
    tri = sum(1 for a, b in pairs for c in adj[a] & adj[b] if c > b)
    tpairs = sum(1 for a, b in pairs if adj[a] & adj[b])
    # components
    seen, comps = set(), []
    for r in R:
        if r in seen:
            continue
        st, comp = [r], {r}
        seen.add(r)
        while st:
            x = st.pop()
            for y in adj[x]:
                if y not in seen:
                    seen.add(y); comp.add(y); st.append(y)
        comps.append(comp)
    big = [c for c in comps if len(c) >= 3]
    n2 = sum(1 for c in comps if len(c) == 2)
    pred_trifree = max(1, sum(len(c) for c in big) + n2)   # Theorem 1 value if triangle-free
    deg = [len(adj[r]) for r in R]
    return dict(n=len(R), P=len(pairs), tri=tri, tpairs=tpairs, ncomp=len(comps),
                nbig=sum(len(c) for c in big), n2=n2, iso=sum(1 for c in comps if len(c) == 1),
                pred_trifree=pred_trifree, maxdeg=max(deg) if deg else 0,
                cyclomatic=len(pairs) - len(R) + len(comps))
