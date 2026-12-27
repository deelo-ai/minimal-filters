"""Concrete sizes of the explicit construction formalised in work/*.lean (formulas transcribed
from the Lean definitions; worst case |NRh| = |NRv| = d^2, |NC| = 2^b - d).
usage: python3 sizes.py"""
def beta_of(d):
    b = 0
    while d > 2 ** (2 ** b):
        b += 1
    return b
def sizes(n, d):
    be = beta_of(d); b = 2 ** be
    m = n + (n + be) + 2 * (2 * b) * 3            # mX
    br = 4 * b * 7 + b + 4 * (2 ** b - d) + 2 * n * d * d + 2 * n * d * d   # card Br (exact, worst case)
    Q = br * (m + 1) * 4                             # card St
    D = 2 * m + 2
    valid_bound = 7 * (m + D + 1) * (Q + 1) * (m + 1) * (D + 1) * 2
    nobs = m + 2 * D + 6 + 3
    final_bound = 2 * (nobs + 1) * (valid_bound + 2) + 2
    T = 2 ** (D + 1) - 1; P = (3 ** (m + 1) - 1) // 2; K = 2 * 4 ** n * b
    k = (nobs + 1) * (K * T + P + 3) + 1
    X = n + d + 1
    return dict(n=n, d=d, beta=be, b=b, m=m, Br=br, NFA=Q, NFA_bound=2368 * X ** 5,
                final_V_bound=final_bound, final_poly=10 ** 12 * X ** 13, k_bits=k.bit_length(),
                k_bits_bound=200 * X * X)
for n, d in [(1, 1), (1, 2), (2, 3), (3, 4), (4, 5), (5, 16), (10, 17), (20, 100)]:
    s = sizes(n, d)
    assert s['NFA'] <= s['NFA_bound'] and s['final_V_bound'] <= s['final_poly'] and s['k_bits'] <= s['k_bits_bound']
    print(s)
print("all bounds consistent")
