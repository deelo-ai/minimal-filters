# Independent check of G1/G3/G4 + completeness/uniqueness of edge patterns for n<=12 (BRGC, MSB first)
def g(x, n): return [((x ^ (x >> 1)) >> (n - 1 - i)) & 1 for i in range(n)]
for n in range(1, 13):
    seen = {}
    for x in range(2 ** n):
        assert sum(g(x, n)) % 2 == x % 2                      # G1
    for x in range(2 ** n - 1):
        a, b = g(x, n), g(x + 1, n)
        e = tuple(u if u == v else '*' for u, v in zip(a, b))
        assert e.count('*') == 1
        j = e.index('*'); tail = e[j + 1:]; k = len(tail)
        assert tail == (() if k == 0 else (1,) + (0,) * (k - 1))  # G3
        assert (x % 2 == 1) == (j < n - 1)                    # G4
        assert e not in seen; seen[e] = x
    # completeness: every u * tail word occurs
    import itertools
    cnt = 0
    for j in range(n):
        for u in itertools.product([0, 1], repeat=j):
            k = n - 1 - j
            w = tuple(u) + ('*',) + (() if k == 0 else (1,) + (0,) * (k - 1))
            assert w in seen; cnt += 1
    assert cnt == 2 ** n - 1
print('Gray facts G1,G3,G4, completeness and uniqueness OK for n=1..12')
