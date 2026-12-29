"""Exact finite checks for the discriminant-six gate. Python standard library."""

from fractions import Fraction as F
from itertools import combinations, product
from math import gcd, isqrt, prod


PRIMES = (5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 83)
POLYS = {
    13: (2**6 * 3**4, 5**6),
    37: (2**6 * 3**4 * 7**4 * 11**4, (5 * 17)**6),
    61: (2**18 * 3**12 * 19**4, 786711750553350144, 94525046763039936, (17 * 29)**6),
}
UNIT = tuple(tuple(F(i == j) for i in range(4)) for j in range(4))


def prime(n):
    return n >= 2 and all(n % d for d in range(2, isqrt(n) + 1))


def valuation(n, p):
    assert n
    e = 0
    while n % p == 0:
        n //= p
        e += 1
    return e


def evaluate(poly, x):
    return sum(c*x**k for k, c in enumerate(poly))


def symbol(a, p):
    b = pow(a, (p-1)//2, p)
    return -1 if b == p-1 else b


def add(x, y):
    return tuple(a+b for a, b in zip(x, y))


def scale(x, c):
    return tuple(a*c for a in x)


def mul(x, y, a, b):
    """i^2=a, j^2=b, ij=-ji in the basis 1,i,j,ij."""
    s, t, u, v = x
    w, h, l, k = y
    return (s*w+a*t*h+b*u*l-a*b*v*k, s*h+t*w+b*(v*l-u*k),
            s*l+u*w+a*(t*k-v*h), s*k+v*w+t*l-u*h)


def det(mat):
    if not mat:
        return 1
    return sum((-1)**i * x * det([r[:i]+r[i+1:] for r in mat[1:]])
               for i, x in enumerate(mat[0]) if x)


def integral_order(basis, a, b):
    vol = det(basis)
    dual = [[det([*basis[:i], e, *basis[i+1:]]) / vol for e in UNIT] for i in range(4)]
    for x, y in product(basis, repeat=2):
        z = mul(x, y, a, b)
        if any(sum(c*d for c, d in zip(z, row)).denominator != 1 for row in dual):
            return False
    return True


def maximal_at_two(basis, a, b, steps):
    if not steps:
        return basis
    for mask in range(1, 16):
        indices = [i for i in range(4) if mask & (1 << i)]
        cand = list(basis)
        v = tuple(sum(basis[i][k] for i in indices) / 2 for k in range(4))
        norm = 2*v[0]**2 - mul(v, v, a, b)[0]
        if (2*v[0]).denominator != 1 or norm.denominator != 1:
            continue
        cand[indices[0]] = v
        if integral_order(cand, a, b):
            enlarged = maximal_at_two(cand, a, b, steps-1)
            if enlarged:
                return enlarged


def algebra(p, m):
    a, h = -m*p, 6//m
    for r in range(5, 10000):
        b = -h*r
        if not prime(r) or symbol(a, r) != 1 or symbol(b, p) != -1:
            continue
        if m % 3 == 0 and symbol(b, 3) != -1:
            continue
        # The odd ramified primes are 3,p. Reciprocity forces ramification at 2.
        t = next(t for t in range(r) if (t*t-a) % r == 0)
        v = (F(0), F(0), F(t, r), F(1, r))
        start = [*UNIT[:3], v]
        assert integral_order(start, a, b)
        basis = maximal_at_two(start, a, b, 2)
        assert basis and abs(4*a*b*det(basis)) == 6*p
        return a, b, basis, v
    raise AssertionError((p, m))


def plane(basis, v):
    # Enumerate all cosets modulo the starting lattice (index four).
    cosets = set()
    for c in product(range(4), repeat=4):
        x = tuple(F(z, 4) for z in c)
        y = (x[0], x[1], x[2]+x[3]*v[2], x[3]*v[3])
        if all(det([*basis[:i], y, *basis[i+1:]]) % det(basis) == 0 for i in range(4)):
            cosets.add(x)
    assert len(cosets) == 4
    return [x[2:] for x in cosets if x[:2] == (0, 0)]


def probe(p, m):
    a, b, basis, v = algebra(p, m)
    cosets = plane(basis, v)
    gram = [[-2*mul(x, y, a, b)[0] for y in (UNIT[2], v)] for x in (UNIT[2], v)]
    delta = det(gram) / len(cosets)**2
    field_disc = a if a % 4 == 1 else 4*a
    inert = 6*p // gcd(6*p, field_disc)
    assert delta == -field_disc * inert**2
    hits = {}
    for c, d in cosets:
        for k, l in product(range(-15, 16), repeat=2):
            u = add(scale(UNIT[2], k+c), scale(v, l+d))
            square = mul(u, u, a, b)
            n = -square[0]
            assert n.denominator == 1 and square[1:] == (0, 0, 0)
            assert add(mul(u, UNIT[1], a, b), mul(UNIT[1], u, a, b)) == (0,)*4
            if n < 3500 and prime(int(n)):
                hits[int(n)] = u
    pairs = 0
    for (n, u), (k, w) in combinations(hits.items(), 2):
        z = mul(u, w, a, b)
        assert z[2:] == (0, 0)
        disc = 4*n*k - (2*z[0])**2
        ratio = disc / delta
        assert disc > 0 and disc % (6*p) == 0
        assert ratio.denominator == 1 and isqrt(int(ratio))**2 == ratio
        pairs += 1
    return int(delta), len(hits), pairs


def polynomial_checks():
    for ell, poly in POLYS.items():
        assert gcd(*poly) == 1 and all(c % 4 == c % 3 == 0 for c in poly[:-1])
        assert poly[-1] % 4 == 1 and poly[-1] % 3
        assert evaluate(poly, F(-16, 27)) < 0 < poly[0]
        if len(poly) == 4:
            d, c, b, a = poly
            assert 18*a*b*c*d-4*b**3*d+b*b*c*c-4*a*c**3-27*a*a*d*d < 0
        roots = [i for i in range(ell) if evaluate(poly, i) % ell == 0]
        assert any((27*i+16) % ell == 0 for i in roots)
        for n in range(1, 500, 2):
            if n % 3 == 0 or (27*n+16) % ell == 0:
                continue
            w = evaluate(poly, n)
            assert w % 4 == n % 4 and w % 3
            if w % ell:
                assert symbol(w, ell) == symbol(27*n+16, ell)
        print(f"ell={ell} unique real root in (-16/27,0), roots mod ell={roots}")
    for n, p, exponent, signs in [(331, 83, 2, (-1, 1)), (49, 61, 1, (1, 1))]:
        w = evaluate(POLYS[61], n)
        assert valuation(w, p) == exponent
        assert (symbol(n, p), symbol(-27*n-16, p)) == signs
        assert symbol(-61, p) == (-1 if p == 83 else 0)
        print(f"j={n} P_-244={w} v_{p}={exponent}, signs={signs}")
    assert 27*331 + 16 == 7*1279
    assert all(prime(r) and symbol(-61, r) == 1 for r in (331, 7, 1279))
    assert 27*49 + 16 == 13*103 and symbol(-61, 103) == -1


def real_edge_checks():
    """Independently count reduced forms and integral points on the two rays."""
    examples = [(13,), (37,), (61,), (73,), (73, 97), (73, 97, 193)]
    for factors in examples:
        n = prod(factors)
        # Reduced positive forms [a,2b,c], 4ac-(2b)^2=4n.
        forms = ambiguous = 0
        for a in range(1, isqrt(4*n//3)+1):
            for b in range(-((a-1)//2), a//2+1):
                c, rem = divmod(b*b+n, a)
                if rem or a > c or (a == c and b < 0):
                    continue
                assert gcd(a, 2*b, c) == 1
                forms += 1
                ambiguous += int(b == 0 or 2*b == a or a == c)
        assert ambiguous == 2**len(factors)
        edges = []
        for m in (3, 6):
            # x^2-m*y^2=n, x>3y>0 implies (9-m)*y^2<n.
            points = []
            for y in range(1, isqrt((n-1)//(9-m))+1):
                x = isqrt(n+m*y*y)
                if x*x-m*y*y == n:
                    assert x > 3*y and gcd(x, y) == 1
                    points.append((x, y))
            edges.append(len(points))
        if n % 24 == 13:
            assert forms % 4 == 2 and edges == [1, 0]
        else:
            assert forms % 4 == 0 and edges == [2**(len(factors)-1)]*2
        print(f"N={n} h={forms} ambiguous={ambiguous} real edge counts={edges}")


if __name__ == "__main__":
    indefinite_basis = [*UNIT[:3], (F(1, 2),)*4]
    assert integral_order(indefinite_basis, 3, -1) and abs(12*det(indefinite_basis)) == 6
    polynomial_checks()
    real_edge_checks()
    count = total = 0
    for p in PRIMES:
        trials = {}
        for m in (1, 2, 3, 6):
            if -m*p % 8 == 1 or -m*p % 3 == 1:
                continue
            trials[m] = probe(p, m)
            total += trials[m][-1]
            count += 1
        print(f"p={p} m -> (trace determinant, prime norms, pairs) {trials}")
    print(f"PASS: {len(PRIMES)} primes, {count} orders, {total} pairs")
