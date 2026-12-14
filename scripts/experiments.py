#!/usr/bin/env python3
"""Independent integer and symbolic checks. Run with Python 3 and SymPy 1.14."""
from collections import Counter
from fractions import Fraction
from functools import cache
from math import gcd, isqrt, prod
import json

import sympy as sp


def square_part(n):
    return prod(p ** (v // 2) for p, v in sp.factorint(n).items())


def minima():
    gains = []
    for n in range(1, 240):
        r = next(x for x in range(n) if (x + 1) * (x + 3) % n == 0)
        u = next(x for x in range(2, n + 2) if (x*x - 1) % n == 0)
        assert r+2 == u
        a = 3*n+1
        t = square_part(a)
        b = a // (t*t)
        cap = 3*u*u+(u*u-1)//n
        k = next(i for i in range(1, cap+1)
                 if i != 3 and isqrt((i*n+1)*a)**2 == (i*n+1)*a)
        y = next(y for y in range(1, t*u+1)
                 if y != t and y*y*b > 1 and (y*y*b-1) % n == 0)
        assert k*n+1 == y*y*b and k <= cap <= 4*u*u
        if k < cap:
            gains.append([n, k, cap])
        if n == 5:
            assert (k, u, cap) == (7, 4, 51)
    for n in range(1, 5000):
        assert (3*n**2+7*n+5)*n+1 == (3*n+1)*(n+1)**2
    return {"tested": 239, "strict_improvements": gains}


@cache
def roots(d):
    return [x for x in range(d) if (x*x-1) % d == 0]


@cache
def frequency(d, h):
    return Counter(h*(x-1) % d for x in roots(d))


def gram(d, h, k):
    rhs = frequency(d, k)
    return Fraction(sum(v*rhs[x] for x, v in frequency(d, h).items()), len(roots(d))**2)


def matrix():
    count = lifts = local = 0
    for ds in ((3,5), (4,7), (8,9,5), (25,11), (3,7,13)):
        d = prod(ds)
        for h in range(-7,8):
            for l in range(-7,8):
                assert gram(d, h, l) == prod(gram(q, h, l) for q in ds)
                count += 1
        for m in range(1,20):
            if gcd(m,d) != 1:
                continue
            for r in roots(d):
                j = ((r-1)*pow(m, -1, d)) % d
                assert (1+m*j)**2 % (m*d) == 1
                lifts += 1
    for p in (3,5,7,11,13):
        for d in (p, p*p, p**3):
            for h in range(-15,16):
                for l in range(-15,16):
                    target = (1 if h % d == l % d == 0 else
                              Fraction(1,2) if h % d == l % d or not (h % d and l % d)
                              else Fraction(1,4))
                    assert gram(d, h, l) == target
                    local += 1
    return {"CRT": count, "lifts": lifts, "local": local}


def discriminants():
    x = sp.Symbol("x")
    primes = list(sp.primerange(3, 48))
    # Coefficients from the explicit Dickson formula, independent of the recurrence.
    for p in primes:
        f = 5 + 2*sum((-1)**j*p*sp.binomial(p-j, j)*x**(p-2*j)/(p-j)
                      for j in range(p//2+1))
        F = sp.Poly(2**(p-1)*f.subs(x, x/2), x, domain=sp.ZZ)
        assert F.is_monic and F.degree() == p and F.is_irreducible
        assert abs(sp.discriminant(f, x))*2 == (2*p)**p * 3**(p-1)
        assert abs(F.discriminant()) == 2**((p-1)**2)*3**(p-1)*p**p
    return primes


def dickson(x, p):
    if p == 3:
        return x*x*x - 3*x
    a, b = 2, x
    for _ in range(1, p):
        a, b = b, x*b-a
    return b


def scan(X):
    squares, odd, costs = [], [], {}
    n, z = 0, 0
    while n <= 3*X+1:
        assert n*(n+1) == 2*z*z
        if 1 <= n <= X:
            squares.append(n)
        if n % 3 == 1 and n >= 4:
            squares.append((n-1)//3)
        n, z = 3*n+4*z+1, 2*n+3*z+1
    # The lemmas odd_trace and all_powers bound all possible odd prime exponents and traces.
    B = 38*X**2
    for p in sp.primerange(3, B.bit_length()):
        x = 3
        while (x-1)**p < B:
            v = 2*dickson(x, p)+5
            y = isqrt(v)
            if y*y == v and y % 6 == 3 and 9 <= y <= 6*X+3:
                odd.append([(y-3)//6, p, x])
            x += 1
        costs[p] = x-3
    indices = sorted(set(squares) | {u[0] for u in odd})
    assert [n for n in indices if n <= 20000] == [1,2,8,16,49,288,560,1681,9800,19040]
    return {"X": X, "indices": indices, "odd_index_prime_trace": odd,
            "squares": sorted(squares), "counts_by_prime": costs, "traces": sum(costs.values())}


def verify_fields(X):
    groups = {}
    sector = 0
    for n in range(1, X+1):
        a = 9*n*(n+1)+1
        D = n*(n+1)*(3*n+1)*(3*n+2)
        s = square_part(D)
        d = D//s**2
        sector += int(s == 2)
        assert a*a-9*s*s*d == 1 and d > 1 and s%2 == 0
        row = groups.setdefault(d, [])
        assert not row or n > 6*row[-1]
        row.append(n)
    return {"X": X, "sector": sector,
            "repeated": {d: r for d, r in groups.items() if len(r) > 1}}


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable Python assertions")
    print(json.dumps({"slopes": minima(), "matrix": matrix(), "primes": discriminants(),
                      "fields": verify_fields(20000), "search": scan(10**9)}, indent=2))
