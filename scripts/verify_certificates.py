"""Exact finite certificates. Run from a checkout with standard Python 3.11+."""

import sys
from collections import Counter
from fractions import Fraction as F
from itertools import combinations, product
from math import comb, gcd, isqrt, prod
from pathlib import Path

sys.dont_write_bytecode = True
import round1_probe as base

if not __debug__:
    raise RuntimeError("The original probe requires Python assertions")

independent_recomputations = Counter()
algebraic_identities = Counter()
input_mutations = Counter()
source_bindings = Counter()


def check_polys(polys):
    assert polys and set(polys.keys()) == {13, 37, 61}, (
        f"POLYS must contain exactly 13, 37, 61; got {list(polys)}")


def polynomial_mutations():
    missing = base.POLYS.copy()
    del missing[61]
    empty = base.POLYS.copy()
    empty.clear()
    for damaged in (missing, empty):
        try:
            check_polys(damaged)
        except AssertionError:
            input_mutations["coverage"] += 1
        else:
            raise AssertionError(("accepted incomplete POLYS", damaged))


def certify(group, actual, expected, *mutations, bucket=algebraic_identities):
    """Run the same predicate on the submitted value and each corrupted one."""
    if actual != expected:
        raise AssertionError((group, actual, expected))
    bucket[group] += 1
    for bad in mutations:
        if bad == expected:
            raise AssertionError(("mutation survived", group, bad))
        input_mutations[group] += 1


def recompute(group, actual, expected, *mutations):
    certify(group, actual, expected, *mutations, bucket=independent_recomputations)


def require(group, test):
    certify(group, test, True)


def hilbert(a, b, p):
    i, j = base.valuation(a, p), base.valuation(b, p)
    u, v = a // p**i, b // p**j
    if p == 2:
        return (-1)**(((u-1)//2)*((v-1)//2) + i*((v*v-1)//8) + j*((u*u-1)//8))
    return base.symbol((-1)**(i*j)*u**j*v**i, p)


def geometry():
    g = (F(1, 2),)*4
    basis = [*base.UNIT[:3], g]
    require("geometry", base.integral_order(basis, 3, -1))
    recompute("geometry", 36, (12*base.det(basis))**2, 6, 144)
    recompute("geometry", (-1, -1), tuple(hilbert(3, -1, p) for p in (2, 3)), (1, -1))
    rays = [(0, 0, 1, 0), (0, -1, 3, -1), (0, 0, 3, -1)]
    inner = lambda x, y: -base.mul(x, y, 3, -1)[0]
    norms = [inner(v, v) for v in rays]
    recompute("geometry", [1, 3, 6], norms, [1, 3, -6])
    sides = [F(inner(rays[i], rays[i-2])**2, norms[i]*norms[i-2]) for i in range(3)]
    recompute("geometry", [3, 2, F(3, 2)], sides, [3, 2, F(2, 3)])
    for i, target in enumerate((F(1, 2), F(3, 4), 0)):
        a, b, c = sides[i-1], sides[i], sides[i-2]
        require("geometry", isqrt(int(a*b*c))**2 == a*b*c)
        recompute("geometry", target, (a*b+c-2*isqrt(int(a*b*c)))/((a-1)*(b-1)))
    for p, l, thickness, ends in [(2, 3, 2, (-1, 1)), (3, 2, 3, (-1, 2))]:
        s4, s3 = {2: (0, -1), 3: (-1, 0)}[l]
        certify("geometry", 1, F(l-1, 12)+F(1-s4, 4)+F(1-s3, 3), 2)
        certify("geometry", thickness, F(12, (l-1)*(p+1)), thickness+1)
        certify("geometry", (p-2, thickness), (sum(ends), ends[1]-ends[0]),
                (p-2, 1), (2-p, -thickness))
    for t in (F(1), F(2), F(3, 5), F(-7, 4)):
        # At two X=1, at three Y=1. Work with squares to avoid complex roots.
        for x2, y2, z, j in [
            (1, -(t+1/t)**2/12, (t-1/t)/2, -4*(t+1/t)**2/27),
            (-(t+3/t)**2/4, 1, (t-3/t)/2, -64/(9*(t+3/t)**2)),
        ]:
            certify("geometry", 0, x2+3*y2+z*z)
            certify("geometry", j, 16*y2/(9*x2), -j)
    for b, x, y in [(3, 2, 1), (6, 5, 2)]:
        certify("geometry", 1, x*x-b*y*y, -1)
        certify("geometry", F(1, 3), F(y, x+1), F(1, 2))
        require("geometry", all(isqrt(1+b*t*t)**2 != 1+b*t*t for t in range(1, y)))


def edges():
    for factors, h, counts in [
        ((13,), 2, (1, 0)), ((37,), 2, (1, 0)), ((61,), 6, (1, 0)),
        ((73,), 4, (1, 1)), ((73, 97), 64, (2, 2)), ((73, 97, 193), 320, (4, 4)),
    ]:
        n = prod(factors)
        require("forms", n % 12 == 1 and all(base.prime(r) for r in factors))
        certify("forms", -4*n, -n if -n % 4 == 1 else -4*n, -n)
        forms = []
        for a in range(1, isqrt(4*n//3)+1):
            for b in range(-((a-1)//2), a//2+1):
                c, rem = divmod(b*b+n, a)
                if rem or a > c or (a == c and b < 0):
                    continue
                require("forms", gcd(a, 2*b, c) == 1 and (2*b)**2-4*a*c == -4*n)
                forms.append((a, 2*b, c))
        ambiguous = sum(b == 0 or b == a or a == c for a, b, c in forms)
        recompute("forms", h, len(forms), h//2)
        recompute("forms", 2**len(factors), ambiguous, 2**(len(factors)-1))
        found = []
        for m in (3, 6):
            pts = []
            for y in range(1, isqrt((n-1)//(9-m))+1):
                x = isqrt(n+m*y*y)
                if x*x-m*y*y == n:
                    require("forms", x > 3*y and gcd(x, y) == 1)
                    pts.append((x, y))
            found.append(len(pts))
        recompute("forms", counts, tuple(found), (counts[0]+1, counts[1]))
        certify("forms", h//2 % 2, int(n % 24 == 13))
        if n % 24 == 1:
            for r in factors:
                certify("forms", (1, 1, 1),
                        tuple(base.symbol(k, r) for k in (2, 3, 6)), (-1, 1, 1))
                # A rational unit becomes square over the unramified quadratic.
                if all(base.symbol(q, r) == 1 for q in factors if q != r):
                    certify("forms", 1, base.symbol(-n//r, r))
                else:
                    certify("forms", 1, pow(-n//r, (r*r-1)//2, r))


def sign_pair(n, d, p):
    return base.symbol(n*d, p), base.symbol(-(27*n+16*d)*d, p)


def jacobi(a, b):
    """Binary reciprocity, including non-coprime and negative numerators."""
    a %= b
    value = 1
    while a:
        while a % 2 == 0:
            a //= 2
            if b % 8 in (3, 5):
                value = -value
        if a % 4 == b % 4 == 3:
            value = -value
        a, b = b % a, a
    return value if b == 1 else 0


def single_prime_filter():
    check_polys(base.POLYS)
    for ell, f in base.POLYS.items():
        accepted = 0
        for d in (1, 2, 4, 9, 27, 81):
            for n in range(1, 400, 2):
                H = 27*n+16*d
                if gcd(n, 6*d) > 1 or n*d*H % ell == 0:
                    continue
                if base.valuation(H, 3) % 2:
                    continue
                rest = n*H
                for r in range(3, isqrt(rest)+1, 2):
                    if rest % r == 0:
                        if r != 3 and base.symbol(-ell, r) != 1:
                            break
                        while rest % r == 0:
                            rest //= r
                else:
                    if rest > 3 and base.symbol(-ell, rest) != 1:
                        continue
                    accepted += 1
                    W = sum(c*n**i*d**(len(f)-1-i) for i, c in enumerate(f))
                    require("single", W > 0 and gcd(W, 6*ell) == 1 and W % 4 == n % 4)
                    x, y = sign_pair(n, d, ell)
                    certify("single", -1, x*y, 1)
                    certify("single", base.symbol(H, ell), base.symbol(W, ell), -base.symbol(H, ell))
                    recompute("single", -1, jacobi(-4*ell, W), 0, 1)
        require("single", accepted > 0)


def polynomial_cases():
    expected = {13: (5184, 15625), 37: (5184*77**4, 85**6),
                61: (2**18*3**12*19**4, 786711750553350144, 94525046763039936, 493**6)}
    check_polys(base.POLYS)
    for ell, f in base.POLYS.items():
        certify("polynomial", f, expected[ell],
                *(f[:i]+(-v,)+f[i+1:] for i, v in enumerate(f)))
        require("polynomial", gcd(*f) == 1 and isqrt(f[-1])**2 == f[-1])
        require("polynomial", gcd(6*ell, f[-1]) == 1 and f[-1] % 12 == 1)
        require("polynomial", all(v % 12 == 0 for v in f[:-1]))
        for i, v in enumerate(f[:-1]):
            require("polynomial", min(base.valuation(v, p) for p in (2, 3)) >= 2*(len(f)-1-i))
        require("polynomial", base.evaluate(f, F(-16, 27)) < 0 < f[0])
        if len(f) == 4:
            d, c, b, a = f
            require("polynomial", 18*a*b*c*d-4*b**3*d+b*b*c*c-4*a*c**3-27*a*a*d*d < 0)
        roots = [x for x in range(ell) if base.evaluate(f, x) % ell == 0]
        recompute("polynomial", {13: [10], 37: [9], 61: [22, 49]}[ell], roots, [])
        branch = -16*pow(27, -1, ell) % ell
        require("polynomial", branch in roots and base.symbol(f[-1]*27, ell) == 1)
        for x in range(ell):
            val = f[-1]*(x-branch)*prod((x-r)**2 for r in roots if r != branch)
            certify("polynomial", base.evaluate(f, x) % ell, val % ell)
        for n in range(1, 500, 2):
            if n % 3 == 0 or (27*n+16) % ell == 0:
                continue
            w = base.evaluate(f, n)
            require("polynomial", w % 4 == n % 4 and w % 3 != 0)
            if w % ell:
                certify("polynomial", base.symbol(w, ell), base.symbol(27*n+16, ell))
    for n, p, w, v, m, signs, inert in [
        (331, 83, 531290205295143540127003, 2, 2, (-1, 1), -1),
        (49, 61, 1954677651388069682377, 1, 1, (1, 1), 0),
    ]:
        recompute("example", w, base.evaluate(expected[61], n), w+1)
        recompute("example", v, base.valuation(w, p), 3-v)
        recompute("example", signs, sign_pair(n, 1, p), tuple(-s for s in signs))
        recompute("example", inert, base.symbol(-61, p), 1)
        # Sign of X affects both affine square roots.
        masks = {1: (1, 1, 1), 2: (1, -1, 1), 3: (-1, 1, 1), 6: (1, 1, -1)}
        x, y, z = masks[m]
        certify("example", (x*y, x*z), signs, (x*y, -x*z))
    certify("example", 27*331+16, 7*1279)
    certify("example", 27*49+16, 13*103)
    for r in (331, 7, 1279, 103):
        require("example", base.prime(r))
        certify("example", -1 if r == 103 else 1, base.symbol(-61, r))
    certify("example", 2, base.valuation(27+16*9, 3))
    certify("example", 3, base.valuation(27+16*27, 3))
    certify("example", 4, base.valuation(27*5+16*27, 3))


def ramified_rows():
    check_polys(base.POLYS)
    for ell, f in base.POLYS.items():
        roots = [x for x in range(ell) if base.evaluate(f, x) % ell == 0]
        branch = -16*pow(27, -1, ell) % ell
        for d in range(1, ell):
            for r in roots:
                if r == branch:
                    continue
                n = d*r % ell
                recompute("ramified", (1, 1), sign_pair(n, d, ell), (1, -1))
                for k in range(ell):
                    w = sum(c*(n+ell*k)**i*d**(len(f)-1-i) for i, c in enumerate(f))
                    recompute("ramified", 1, base.valuation(w, ell), 0, 2)


def lattices():
    count = pairs = 0
    for p in base.PRIMES:
        require("order", base.prime(p))
        for m in (1, 2, 3, 6):
            if -m*p % 8 == 1 or -m*p % 3 == 1:
                continue
            a, b, basis, v = base.algebra(p, m)
            r = -b//(6//m)
            ram = tuple(q for q in (2, 3, p, r) if hilbert(a, b, q) == -1)
            recompute("order", (2, 3, p), ram, (3, p))
            require("order", base.integral_order(basis, a, b))
            recompute("order", 6*p, abs(4*a*b*base.det(basis)), 12*p)
            cosets = base.plane(basis, v)
            step = len(cosets)
            # The nontrivial plane coset can be (0,1/2) or (1/2,1/2).
            shift = max(c for c, e in cosets)
            certify("order", set(cosets), {(i*shift, F(i, step)) for i in range(step)})
            j = base.UNIT[2]
            k = base.add(base.scale(j, shift), base.scale(v, F(1, step)))
            A, B, C = (-base.mul(j, j, a, b)[0], -2*base.mul(j, k, a, b)[0],
                       -base.mul(k, k, a, b)[0])
            require("order", all(t.denominator == 1 for t in (A, B, C)))
            A, B, C = map(int, (A, B, C))
            delta = 4*A*C-B*B
            d = a if a % 4 == 1 else 4*a
            hp = 6*p//gcd(6*p, d)
            certify("order", -d*hp**2, delta, d*hp**2, -4*d*hp**2, 4*A*C+B*B)
            certify("order", {1: 36, 2: 72, 3: 12, 6: 24}[m]*p, delta, 6*p)
            certify("order", F(delta, 4), A*C-F(B*B, 4), F(delta, 2))
            if hp != 6//m:
                certify("order", hp, gcd(A, B, C), 6//m)
            hits = {}
            for c, e in sorted(cosets):
                for x, y in product(range(-15, 16), repeat=2):
                    w = int((y+e)*step)
                    u = int(x+c-w*shift)
                    n = A*u*u+B*u*w+C*w*w
                    require("norm", n >= 0 and n % hp == 0)
                    if gcd(n, 6) == 1:
                        require("norm", m == 6 or (m == 3 and p % 4 == 3))
                    if n < 3500 and base.prime(n):
                        hits[n] = (u, w)
            for (n, (x, y)), (t, (u, w)) in combinations(hits.items(), 2):
                z = -(2*A*x*u+B*(x*w+y*u)+2*C*y*w)
                D = 4*n*t-z*z
                index = abs(x*w-y*u)
                require("pair", index > 0 and D > 0 and D % (6*p) == 0)
                certify("pair", D, delta*index**2, delta*(index+1)**2)
                # [xJ+yK,uJ+wK] = (xw-yu)[J,K] in the quadratic field.
                comm = 2*b*v[3]/step
                certify("pair", D, -a*(index*comm)**2, a*(index*comm)**2)
            original = base.probe(p, m)
            recompute("order", original, (delta, len(hits), comb(len(hits), 2)))
            count += 1
            pairs += original[2]
            if (p, m) == (43, 3):
                certify("witness", (a, b, A, B, C), (-129, -10, 10, 2, 13))
                certify("witness", (13, 661, 184), (C, A+7*B+49*C, B+14*C))
                require("witness", base.prime(661) and 661 % 24 == 13)
                certify("witness", 516, 4*13*661-184**2, 12*43+1)
    certify("order", (17, 43, 16045), (len(base.PRIMES), count, pairs))
    print(f"Original probe and independent Gram computation: {len(base.PRIMES)} primes, "
          f"{count} orders, {pairs} pairs")


def fields():
    for j, active in [(F(-1, 2), 3), (F(-5, 11), 3), (F(-1), 0),
                      (F(331), 6), (F(49), 6), (F(-16, 27), 0), (F(0), 0)]:
        edge = 6 if j > 0 else 3 if -16 < 27*j < 0 else 0
        certify("fields", active, edge, 6 if active != 6 else 3)
        if active:
            require("fields", gcd(j.numerator, 6) == 1 and j.denominator % 3 != 0)
    # t^3=5. Norm(a+b*t+c*t^2) by multiplication and by the cubic identity.
    certify("fields", -675, -27*5**2, 675)
    require("fields", 1**3 < 5 < 2**3 and base.prime(5) and F(2, 4) < F(16, 27))
    for scale in (F(1), F(-1, 4)):
        den = scale.denominator**3
        check_polys(base.POLYS)
        for ell, f in base.POLYS.items():
            a, b, c = f[0], f[1]*scale, 0
            if len(f) == 4:
                a += 5*f[3]*scale**3
                c = f[2]*scale**2
            norm = base.det([[a, 5*c, 5*b], [b, a, 5*c], [c, b, a]])
            recompute("fields", norm, a**3+5*b**3+25*c**3-15*a*b*c, -norm)
            W = norm*den**(len(f)-1)
            require("fields", W.denominator == 1 and W % 3 != 0)
            require("fields", (W-(5*scale**3*den)**(len(f)-1)) % 4 == 0)
            cases = {(1, 13): [(23, 19, 0), (1861, 1455, 6)], (1, 37): [(67, 57, 3)],
                     (1, 61): [(101, 54, 6)], (F(-1, 4), 13): [(4909, 1995, 6)],
                     (F(-1, 4), 61): [(409, 286, 6), (3061, 2026, 6)]}
            for p, residue, m in cases.get((scale, ell), []):
                require("fields", base.prime(p) and base.symbol(-ell, p) == -1)
                recompute("fields", 1, base.valuation(int(W), p), 0, 2)
                roots = [x for x in range(p)
                         if (x**3*den-5*scale.numerator**3) % p == 0
                         and base.evaluate(f, x) % p == 0]
                recompute("fields", [residue], roots, [], [p-residue])
                signs = sign_pair(residue, 1, p)
                actual = {(1, 1): 1, (-1, 1): 2, (-1, -1): 3, (1, -1): 6}.get(signs, 0)
                recompute("fields", m, actual, 1, 2)
                certify("fields", m == 0, (27*residue+16) % p == 0, m != 0)
    certify("fields", (7, 8), (3**2-2, 6**2-4*7), (7, -8))
    for p in (5, 7, 11, 13, 17, 19, 23, 29, 31):
        for r in (73, 97, 193):
            if base.symbol(r, p) == -1:
                require("fields", all((u*u-r) % p != 0 for u in range(p)))
    for f in range(1, 10):
        for swapped, fixed in product(range(4), repeat=2):
            # Exchanged roots contribute twice when Frobenius^f is a reflection.
            valuation = f*(2*swapped+fixed)
            if valuation % 2:
                require("fields", f % 2 == fixed % 2 == 1)
    for n in (13, 37, 61, 73, 7081, 1366633):
        require("coordinates", all((k*k-12*n) % 72 != 0 for k in range(72)))
    for j in (F(-1, 2), F(-5, 11), F(331), F(49), F(3), F(1, 27)):
        s = F(2, 7)
        j2, j4, j10 = 12*(j+1)*s, 6*(j*j+j+1)*s**2, j**3*s**5
        certify("coordinates", j, 12**10*j10**2/(j2**2-24*j4)**5, -j)
        certify("coordinates", 0, 16+27*j+(-27*j-16), 32)
    for p in (5, 7, 11, 13, 17, 19, 23, 29, 31, 37):
        for d in range(1, p):
            counts = Counter((x*x-d*y*y) % p for x, y in product(range(p), repeat=2))
            chi = base.symbol(d, p)
            require("sieve", all(counts[i] == p-chi for i in range(1, p)))
            g = 1-(1-F(1, p))*(1-F(chi, p))
            recompute("sieve", g, F(counts[0], p*p), 1-(1-F(1, p))*(1+F(chi, p)))
            require("sieve", 0 < g <= F(2, p))
            for sign in (1, -1):
                actual = sum(v for k, v in counts.items() if base.symbol(k, p) == sign)
                recompute("sieve", F(actual, p*p), (1-g)/2, 1-g)
    # Explicit product formula and inert parity for negative rational integers.
    for n in (73, 73*97):
        primes = [p for p in (2, 3, 73, 97) if n % p == 0 or p < 5]
        for w in range(-499, 500):
            if not w or w % 4 != 1 or w % 3 == 0:
                continue
            other = [p for p in range(5, abs(w)+1) if w % p == 0 and p not in primes and base.prime(p)]
            parity = sum(base.valuation(w, p) for p in other if base.symbol(-n, p) == -1)
            sign = 1 if w > 0 else -1
            recompute("reciprocity", sign, (-1)**parity*prod(hilbert(-n, w, p) for p in primes),
                    -sign)


def parameters():
    # Witnesses for the dimensionless margins only. No numerical PNT constant.
    small = F(1, 10**5)
    P = dict(eta=F(1, 2000), c5=F(1, 30000), D=F(1, 100), Z=6,
             medium=F(1, 10), delta=F(1, 10**7), ratio=10**8,
             gap=F(1, 16), prefix=F(1, 1024), cost=F(1, 400), omega=small,
             sigma=F(9, 10), vertical=F(92, 100), trunc=20, inverse=4,
             density=48, logpower=9, zero_ratio=28, fourier=6, width=F(1, 2))

    def valid(eta, c5, D, Z, medium, delta, ratio, gap, prefix, cost, omega,
              sigma, vertical, trunc, inverse, density, logpower, zero_ratio, fourier, width):
        return all([
            0 < eta < F(1, 1000), 0 < 6*c5 < eta/2, Z > 4,
            max(eta+2*D+F(1, 2), 2*eta+3*D) < F(55, 100),
            0 < medium < 1, 1-medium/2 <= F(19, 20),
            0 < delta < small, 2*(10*delta+F(20, ratio)) < omega <= small,
            # log 5 < 2 and log 2 < 1 by the exponential series.
            prefix/2 > 3*small, 4*prefix < gap, gap > 3*small,
            0 < cost < F(1, 200), 2*omega < F(1, 8),
            delta/2+F(1, 8)+gap < F(1, 2),
            F(9, 10) <= sigma < vertical < 1,
            2+inverse*(1-sigma)+trunc*(F(1, 2)-sigma) < 0,
            4 <= inverse < trunc, inverse+trunc <= 26,
            2*(inverse+trunc) <= density <= 52, 2+3+1+1+2 <= logpower <= 10,
            zero_ratio > 2*(10+3), 0 < width < 1,
            (1-width)*(fourier-1) > width,
        ])

    require("parameters", valid(**P))
    for key, bad in dict(eta=F(1, 1000), c5=F(1, 10000), D=F(1, 20), Z=4,
                         medium=F(1, 20), delta=small, ratio=100, gap=F(1, 2),
                         prefix=F(1, 32), cost=F(1, 200), omega=small/10, sigma=F(4, 5),
                         vertical=1, trunc=5, inverse=2, density=47, logpower=8,
                         zero_ratio=26, fourier=2, width=F(9, 10)).items():
        if valid(**{**P, key: bad}):
            raise AssertionError(("accepted parameter mutation", key, bad))
        input_mutations["parameters"] += 1
    for j in range(101):
        require("parameters", (j+1)**2 <= comb(j+3, 3))
    for d in range(1, 9):
        for a in range(-d, d+1):
            x = F(a, d)
            certify("parameters", 3+4*x+(2*x*x-1), 2*(1+x)**2, 2*(1+x)**2+1)
    require("parameters", F(11, 10)**2+F(1, 2)**2 < F(14, 10)**2)
    require("parameters", F(136, 100)+F(5, 200) < F(14, 10) < F(145, 100))
    require("parameters", F(3)-F(32, 9) < 0 and F(24, 10)-8 < 0)
    certify("parameters", F(101, 200), (1+F(1, 100))/2, F(101, 100))
    certify("parameters", F(4, 3), F(16, 12), 1)
    certify("parameters", F(1, 6), F(1, 3)/2, F(1, 3))


def jumps():
    # Exact finite circle model for the multiple-threshold argument.
    angles = (F(1, 101), F(1, 17), F(1, 7))
    xi = F(1, 100000)
    dist = lambda t: min(t % 1, (-t) % 1)
    sums = lambda choices: [sum(c*a for c, a in zip(v, angles))
                            for v in product(choices, repeat=len(angles)) if any(v)]
    require("angles", min(map(dist, sums((-4, -2, 0, 2, 4)))) >= xi)
    for thresholds in [(F(1, 11),), (F(1, 11), F(2, 13), F(3, 10))]:
        Z = sums((-1, 1))
        points = [(sign*t-z) % 1 for t in thresholds for sign in (-1, 1) for z in Z]
        require("angles", min(dist(a-b) for a, b in combinations(points, 2)) >= xi/4)
        for p in points:
            for side in (3, 6):
                def parity(x):
                    return sum((dist(x+z) < t if side == 3 else dist(x+z) > t)
                               for z in Z for t in thresholds) % 2
                left, right = parity(p-xi/8), parity(p+xi/8)
                certify("angles", 1-left, right, left)
                certify("angles", right, parity(-p-xi/8))


def manuscript():
    # Bind delicate statements to the text. Test damaged versions in memory only.
    tex = (Path(__file__).resolve().parents[1]/"paper"/"main.tex").read_text("ascii")
    # One exact context per site, with one independent edit per target.
    claims = [
        (r"I_3=(-16/27,0),\qquad I_6=(0,\infty).",
         (r"I_3=(-16/27,0)", r"I_3=(-16/27,1)")),
        (r"Assume $v(j_0)\le0$ above $2$ and $v(j_0)<2$ above $3$.",
         (r"v(j_0)<2", r"v(j_0)\le2")),
        (r"\exp\left(c_0\frac{\log_2 x}{(\log_3 x)^2}\right).",
         (r"(\log_3 x)^2", r"\log_3 x")),
        (r"$v_3(H)$ even, where $H=27n+16d$",
         (r"27n+16d", r"27n-16d")),
        (r"degree $h'=h(K)/2$",
         (r"h(K)/2", r"h(K)/3")),
        (r"v_2(\alpha)\ge2,\qquad v_3(\alpha)\ge2",
         (r"v_3(\alpha)\ge2", r"v_3(\alpha)\ge3"),
         (r"v_2(\alpha)\ge2", r"v_2(\alpha)\ge3")),
        (r"P_D(X)\equiv(27X+16)S(X)^2\pmod\ell.",
         (r"27X+16", r"27X-16"),
         (r"S(X)^2", r"S(X)^3")),
        (r"\qquad \N F_p=mp,\qquad F_p^2=-mp .",
         (r"F_p^2=-mp", r"F_p^2=mp")),
        (r"Suppose $p\nmid6N$ is inert in $K$, $j_0\in\Z_p$ reduces off the",
         (r"\nmid6N", r"\mid6N")),
        (r"as in Lemma~\ref{central} with $F_pu=-uF_p$. Put",
         (r"F_pu=-uF_p", r"F_pu=uF_p")),
        (r"\Delta_p&=\det(T|_{L_p})=|d_p|h_p^2,\qquad",
         (r"\Delta_p&=\det(T|_{L_p})=|d_p|h_p^2", r"\Delta_p&=|d_p|h_p")),
        (r"\covol_Q L_p=\sqrt{\Delta_p}/2 .",
         (r"\covol_Q L_p=\sqrt{\Delta_p}/2", r"\covol_Q L_p=\sqrt{\Delta_p}")),
        (r"4N_1N_2-(z')^2=\N([u_1,u_2])",
         (r"4N_1N_2-(z')^2=\N([u_1,u_2])", r"4N_1N_2+(z')^2=\N([u_1,u_2])")),
        (r"=\Delta_p[L_p:\Z u_1+\Z u_2]^2>0 .",
         (r"[L_p:\Z u_1+\Z u_2]^2", r"[L_p:\Z u_1+\Z u_2]")),
        (r"$36,72,12,24$. A representation prime to six requires $m=3$ or",
         (r"36,72,12,24", r"36,72,24,24")),
        (r"$10x^2+2xy+13y^2$. The pair $V_1,J+7V_1$ has prime norms $13,661$",
         (r"10x^2+2xy+13y^2", r"10x^2-2xy+13y^2")),
        (r"and $4\cdot13\cdot661-184^2=516$. This is an algebraic equality",
         (r"4\cdot13\cdot661-184^2=516", r"4\cdot13\cdot661-184^2=515")),
        (r"$H=27n+16d$, $W_N=d^{h'}P_D(j_0)$",
         (r"27n+16d", r"27n-16d")),
        (r"In (S), if $p=\ell\nmid ndH$ and $p\mid W_\ell$, then",
         (r"p=\ell\nmid ndH", r"p=\ell\mid ndH")),
        (r"$m=1$, $u=\pm F_p$ and $v_p(W_\ell)=1$.",
         (r"v_p(W_\ell)=1", r"v_p(W_\ell)=2")),
        (r"At $j_0=331$, $P_{-244}(331)=531290205295143540127003$ has",
         (r"P_{-244}(331)=531290205295143540127003", r"P_{-244}(331)=0")),
        (r"At $j_0=49$, $P_{-244}(49)=1954677651388069682377$ has valuation",
         (r"P_{-244}(49)=1954677651388069682377", r"P_{-244}(49)=0")),
        (r"$p\nmid6N$. Such a prime satisfies $(r/p)=1$ for every $r\mid N$.",
         (r"\nmid6N", r"\mid6N")),
        (r"\operatorname{sgn}W_N=\prod_{p\nmid6N,\ p\ {\rm inert}}(-1)^{v_p(W_N)} .",
         (r"\nmid6N", r"\mid6N"),
         (r"(-1)^{v_p(W_N)}", r"(1)^{v_p(W_N)}")),
        (r"the identity. Finally if $(r/p)=-1$ at $p\nmid6N$, every local",
         (r"\nmid6N", r"\mid6N")),
        (r"\log|W_N|\ll_{j_0}\sqrt N\log^2(2N).",
         (r"\sqrt N\log^2(2N)", r"\sqrt N\log(2N)")),
        (r"\sum_{a\le2\sqrt N}\frac{\tau(a)}a\ll\sqrt N\log^2(2N).",
         (r"\sqrt N\log^2(2N)", r"\sqrt N\log(2N)")),
        (r"Consequently $h'h(\alpha)\ll\sqrt N\log^2(2N)$. By the primitive",
         (r"\sqrt N\log^2(2N)", r"\sqrt N\log(2N)")),
        (r"$p\ge4Y^2/3$ suffices for uniqueness per sublattice by",
         (r"p\ge4Y^2/3", r"p\ge Y^2")),
        (r"$6c_5<\eta/2$. With $Z=V_0^6$ impose $(-\ell/r)=1$ for all",
         (r"6c_5<\eta/2", r"6c_5>\eta/2")),
        (r"\log a\le Cs(\log s)^2,\qquad \omega(a)\le10^{-5}s,\label{cost}\\",
         (r"\log a\le Cs(\log s)^2", r"\log a\le Cs\log s")),
        (r"&\left\|\sum_{r\mid a} b_r\theta_r\right\|\ge\xi=e^{-s/16}",
         (r"\xi=e^{-s/16}", r"\xi=e^{-s/2}")),
        (r"four. If each group has prime product below $D_*=e^{s/1024}$,",
         (r"D_*=e^{s/1024}", r"D_*=e^{s/32}")),
        (r"open arc of length $\xi/8$ such that $W_{aq}<0$",
         (r"\xi/8", r"\xi/2")),
        (r"open subarc of length $\xi/8$ has odd parity",
         (r"\xi/8", r"\xi/2")),
        (r"D(\sigma,T)\ll T^{48(1-\sigma)}(\log T)^{9}",
         (r"T^{48(1-\sigma)}", r"T^{47(1-\sigma)}"),
         (r"(\log T)^{9}", r"(\log T)^{8}")),
        (r"using $52\log T\le V_0/2$ eventually and $c_{10}/(2b_2)>13$.",
         (r"c_{10}/(2b_2)>13", r"c_{10}/(2b_2)<13")),
        (r"negative arc has length $w=e^{-s/16}/8$",
         (r"e^{-s/16}/8", r"e^{-s/16}/4")),
        (r"since $\log V_0=o(s)$, $s=o(V_0)$ and $\delta/2+1/8+1/16<1/2$.",
         (r"\delta/2+1/8+1/16<1/2", r"\delta/2+1/8+1/16>1/2")),
        (r"\eqref{lower} with $c_0=\delta\kappa/2$ and the claimed lower",
         (r"c_0=\delta\kappa/2", r"c_0=\delta\kappa")),
        (r"Eisenstein and the negative cubic discriminant $-675$ give the",
         (r"$-675$", r"$675$")),
        (r"the corresponding prime is $409$, with residue $286$ and $m=6$.",
         (r"residue $286$ and $m=6$", r"residue $286$ and $m=3$")),
        (r"P_{-52}&:\ (2^6 3^4,5^6),\\",
         ("(2^6 3^4,", "(2^5 3^4,"), (",5^6)", ",5^5)")),
        (r"P_{-148}&:\ (2^6 3^4 7^4 11^4,85^6),\\",
         ("2^6 3^4 7^4 11^4", "2^6 3^4 7^4 11^3"), ("85^6", "85^5")),
        (r"P_{-244}&:\ (2^{18}3^{12}19^4,786711750553350144,\\" "\n"
         r" &\hspace{41mm}94525046763039936,493^6).",
         ("19^4", "19^3"), ("786711750553350144", "786711750553350145"),
         ("94525046763039936", "94525046763039937"), ("493^6", "493^5")),
    ]
    counts = {context: 1 for context, *_ in claims}
    # Shared targets occur once in each listed context.
    counts.update(Counter(target for _, *edits in claims for target, _ in edits))

    def mismatch(source):
        return next((key for key, n in counts.items() if source.count(key) != n), None)

    failed = mismatch(tex)
    if failed:
        raise AssertionError(("manuscript occurrence mismatch", failed, counts[failed]))
    for context, *edits in claims:
        for original, damaged in edits:
            assert context.count(original) == 1
            start = tex.index(context) + context.index(original)
            mutated = tex[:start] + damaged + tex[start+len(original):]
            if mismatch(mutated) is None:
                raise AssertionError(("accepted manuscript mutation", context, damaged))
        source_bindings["source"] += 1


def main():
    buckets = (independent_recomputations, algebraic_identities, input_mutations, source_bindings)
    for bucket in buckets:
        bucket.clear()
    required = ("geometry forms polynomial example ramified single fields coordinates sieve reciprocity "
                "parameters angles source order norm pair witness").split()
    check_polys(base.POLYS)
    polynomial_mutations()
    geometry()
    edges()
    polynomial_cases()
    ramified_rows()
    single_prime_filter()
    fields()
    parameters()
    jumps()
    manuscript()
    lattices()
    executed = independent_recomputations + algebraic_identities + source_bindings
    missing = [group for group in required if executed[group] <= 0]
    assert not missing, f"Missing or empty check groups: {missing}"
    assert input_mutations["coverage"] == 2, "Missing POLYS mutations"
    print(f"independent_recomputations={independent_recomputations.total()}")
    print(f"algebraic_identities={algebraic_identities.total()}")
    print(f"input_mutations={input_mutations.total()}")
    print(f"source_bindings={source_bindings.total()}")
    print("PASS")


if __name__ == "__main__":
    main()
