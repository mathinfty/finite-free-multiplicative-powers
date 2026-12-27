"""Exact finite tests for normalized multiplicative convolution powers.

Python 3.11 standard library. Use --angles for additional floating-point
diagnostics with NumPy. Coefficients are in ascending order.
"""
from fractions import Fraction as F
from math import comb, isqrt
from random import Random
import sys

rng = Random(27122026)


def mul(a, b):
    out = [0]*(len(a)+len(b)-1)
    for i, x in enumerate(a):
        for j, y in enumerate(b):
            out[i+j] += x*y
    return out


def monic(r):
    out = [1]
    for u in r:
        out = mul(out, [-u, 1])
    return out


def product_linear(v):
    p = [1]
    for x in v:
        p = mul(p, [1, x])
    return p


def ordinary(p):
    return [j*c for j, c in enumerate(p) if j]


def scale(p, a):
    return [c*a for c in p]


# Dyadic intervals enclose every operation. In the Sturm step we drop
# the exact leading cancellation symbolically and keep all other bounds.
BITS = 1200
ONE = 1 << BITS


def rational(x):
    x = F(x)
    v = x.numerator*ONE
    return (v//x.denominator, -((-v)//x.denominator))


def half_power(x, j):
    """x^(j/2) for x rational and nonnegative, j integral."""
    if x == 0:
        assert j >= 0
        return rational(int(j == 0))
    y = F(x)**j
    q = isqrt((y.numerator*ONE**2)//y.denominator)
    return (q, q+(q*q*y.denominator != y.numerator*ONE**2))


def times(a, c):
    v, w = a[0]*c, a[1]*c
    return (min(v, w), max(v, w))


def sign(a):
    if a[0] > 0:
        return 1
    if a[1] < 0:
        return -1
    if a == (0, 0):
        return 0
    raise ArithmeticError("Increase dyadic precision")


def interval_product(a, b):
    vals = [x*y for x in a for y in b]
    return (min(vals)//ONE, -((-max(vals))//ONE))


def interval_ratio(a, b):
    assert sign(b)
    vals = [(x*ONE)//y for x in a for y in b]
    opp = [(-x*ONE)//y for x in a for y in b]
    return (min(vals), -min(opp))


def negative_remainder(a, b):
    c = list(a)
    while len(c) >= len(b):
        f = interval_ratio(c[-1], b[-1])
        start = len(c)-len(b)
        for i, t in enumerate(b[:-1], start):
            l, u = interval_product(t, f)
            c[i] = (c[i][0]-u, c[i][1]-l)
        c.pop()
    for ai in c[::-1]:
        if sign(ai):
            break
        c.pop()
    return [(-b, -a) for a, b in c]


def variations(signs):
    nz = [s for s in signs if s]
    return sum(a != b for a, b in zip(nz, nz[1:]))


def sturm(p, at_one=False):
    """For square-free p with nonzero constant. Explicit failure otherwise."""
    assert sign(p[0]) and sign(p[-1])
    a, b = list(p), [times(c, j) for j, c in enumerate(p) if j]
    chain = [a]
    while b:
        chain.append(b)
        a, b = b, negative_remainder(a, b)
    assert len(chain[-1]) == 1
    plus = variations(sign(a[-1]) for a in chain)
    minus = variations((-1)**(len(a)-1)*sign(a[-1]) for a in chain)
    zero = variations(sign(a[0]) for a in chain)
    if not at_one:
        return (minus-zero, zero-plus)
    one = variations(sign((sum(x for x, y in a), sum(y for x, y in a)))
                     for a in chain)
    return (minus-zero, zero-one, one-plus)


def mult_checks():
    check_derivative = count = 0
    for n in range(2, 10):
        for lam in [[0]*(n-1)+[1], [0]+[2]*(n-1), [2]*(n-1)+[3],
                    [rng.randrange(1, 17) for _ in range(n)]]:
            e = [(-1)**k*x for k, x in enumerate(monic(lam)[::-1])]
            a = [F(x, comb(n, k)) for k, x in enumerate(e)]
            for j in [2*n-3, 2*n-1]:
                P = [times(half_power(u, j), comb(n, k))
                     for k, u in enumerate(a) if u]
                assert sturm(P) == (len(P)-1, 0)
                count += 1
            for t in [1, 2, 4, 7]:
                # Shift b is a formal variable. For fixed k, e_k(lambda+b)
                # has coefficient C(n-i,k-i)e_i at b^(k-i).
                shifted = [[F(comb(n-i, k-i)*e[i], comb(n, k))
                            for i in range(k, -1, -1)] for k in range(n+1)]
                for k in range(1, n+1):
                    Q = [1]
                    for _ in range(t-1):
                        Q = mul(Q, shifted[k])
                    f = scale(mul(Q, shifted[k]), comb(n, k))
                    assert ordinary(f) == scale(mul(shifted[k-1], Q), n*t*comb(n-1, k-1))
                    assert scale(f, k) == scale(mul(shifted[k], Q), n*comb(n-1, k-1))
                    check_derivative += 1
    print("Schur-Szego derivative identities", check_derivative,
          "strict multiplicative counts", count)


def alternating_sums():
    count = 0
    for n in range(2, 13):
        for b in [0, 1, 3, 37]:
            for j in range(-1 if b else 1, 2*n+2, 2):
                m = min(n, j//2+1)
                y = int(b == 0)
                P = [times(half_power(k+b, j), (-1)**(n-k)*comb(n, k))
                     for k in range(y, n+1)]
                assert sturm(P, True) == (0, m-y, (n-m) % 2), (n, b, j)
                count += 1
    print("Alternating sums by interval Sturm on three intervals", count)


def short_support():
    counts = witnesses = 0
    for n in range(3, 13):
        for r in range(2, n):
            for j in range(n-r+1):
                for roots in [[1]*r, [rng.randrange(1, 9) for _ in range(r)]]:
                    p = product_linear(roots)
                    a = [F(c, comb(n, j+k)) for k, c in enumerate(p)]
                    # Check the two half-steps above r-1.
                    for e in [2*r-1, 2*r+1]:
                        out = [times(half_power(c, e), comb(n, j+k))
                               for k, c in enumerate(a)]
                        assert sturm(out) == (r, 0)
                        counts += 1
                    # Every forbidden half-integer on the test input.
                    if n == r+1 and j == 1 and all(v == 1 for v in roots):
                        for e in range(1, 2*r-2, 2):
                            out = [times(half_power(c, e), comb(n, j+k))
                                   for k, c in enumerate(a)]
                            assert sum(sturm(out)) < r
                            witnesses += 1
    print("Short support strict tests", counts, "obstructions", witnesses)


def moving_derivatives():
    tests = 0
    for n in range(2, 12):
        for j in range(n):
            for l in range(n-j):
                r = n-j-l
                x = [F(rng.randrange(1, 20), 7) for i in range(r)]
                e = product_linear(x)
                t = n+1
                a = [F(e[k], comb(n, j+k)) for k in range(r+1)]
                Q = [0]*(n+1)
                for k in range(r+1):
                    Q[j+k] = a[k]**(t-1)
                q = [comb(n-1, k)*Q[k+1] for k in range(n)]
                # Omit j infinite and l zero arguments from polarized q.
                for _ in range(j):
                    q = [F((k+1)*c, len(q)-1) for k, c in enumerate(q[1:])]
                q = q[::-1]
                for _ in range(l):
                    q = [F((k+1)*c, len(q)-1) for k, c in enumerate(q[1:])]
                q = q[::-1]
                assert q == [comb(r-1, k)*a[k+1]**(t-1) for k in range(r)]
                # The derivative of the actual compact expression.
                i = rng.randrange(r)
                rest = product_linear(x[:i]+x[i+1:])
                direct = t*sum(a[k+1]**(t-1)*rest[k] for k in range(r))
                alt = t*sum(F(q[k], comb(r-1, k))*rest[k] for k in range(r))
                assert direct == alt
                tests += 1
    print("Zero/infinite coordinate derivative contractions", tests)


def monic_gcd(a, b):
    a, b = list(a), list(b)
    while a and a[-1] == 0:
        a.pop()
    while b and b[-1] == 0:
        b.pop()
    while b:
        c = list(a)
        while len(c) >= len(b):
            f = F(c[-1], b[-1])
            for j, x in enumerate(b, len(c)-len(b)):
                c[j] -= f*x
            while c and c[-1] == 0:
                c.pop()
        a, b = b, c
    return [F(x, a[-1]) for x in a]


def simple_part(a):
    d = monic_gcd(a, [j*x for j, x in enumerate(a)][1:])

    # Divide by the monic gcd once, then remove every common
    # root with it from the resulting square-free polynomial.
    def divide(p, q):
        p, r = list(p), []
        while len(p) >= len(q):
            c = F(p[-1], q[-1])
            r.append(c)
            for j, x in enumerate(q, len(p)-len(q)):
                p[j] -= c*x
            p.pop()
        assert not any(p)
        return r[::-1]
    sf = divide(a, d)
    return divide(sf, monic_gcd(sf, d))


def derivative_support():
    from collections import Counter
    tests = 0
    for n in range(2, 10):
        for m in range(1, n+1):
            for ell in range(1, n+1):
                p = [1]*m+[rng.randrange(2, 6) for _ in range(n-m)]
                q = [2]*ell+[rng.randrange(3, 7) for _ in range(n-ell)]
                e, f = product_linear(p), product_linear(q)
                P = [(-1)**j*F(e[j]*f[j], comb(n, j)) for j in range(n+1)][::-1]
                S = simple_part(P)
                for i in range(n):
                    g = product_linear(p[:i]+p[i+1:])
                    D = [(-1)**j*F(g[j-1]*f[j], comb(n, j))
                         for j in range(n, 0, -1)]
                    actual = monic_gcd(S, D)
                    claim = [1]
                    for x, r in Counter(p).items():
                        for y, k in Counter(q).items():
                            if x != p[i] and r+k == n+1:
                                claim = mul(claim, [-x*y, 1])
                    assert actual == claim, (p, q, i, actual, claim)
                    tests += 1
    print("Simple-root derivative support by rational gcd", tests)


def angles():
    import numpy as np
    nr = np.random.default_rng(2301)
    cases = 0
    for n in range(2, 9):
        for t in sorted({1, 2, n-1, n-0.99, n-0.5, n+0.3}):
            for _ in range(130):
                theta = np.pi/t
                arg = nr.uniform(0, theta, n)
                if cases % 2 == 0:
                    arg[0] = 0
                    arg[-1] = theta
                lam = np.exp(nr.uniform(-1.4, 1.4, n)+1j*arg)
                ec = np.poly(lam)*((-1.)**np.arange(n+1))
                coeff = np.array([comb(n, j) for j in range(n+1)])
                if t == int(t):
                    powered = (ec/coeff)**int(t)
                else:
                    ell = np.log(ec/coeff)
                    ell[-1] = ell[-1].real+1j*arg.sum()
                    powered = np.exp(t*ell)
                roots = np.roots(((-1.)**np.arange(n+1))*powered*coeff)
                lo, hi = t*arg.min(), t*arg.max()
                assert len(roots) == n
                assert np.all((roots*np.exp(-1j*lo)).imag >= -1e-5*np.abs(roots))
                assert np.all((roots*np.exp(-1j*hi)).imag <= 1e-5*np.abs(roots))
                cases += 1
    print("Floating sector checks only (NumPy)", cases)


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Assertions must be enabled")
    mult_checks()
    alternating_sums()
    short_support()
    moving_derivatives()
    derivative_support()
    print("All exact checks passed.")
    if "--angles" in sys.argv:
        angles()
