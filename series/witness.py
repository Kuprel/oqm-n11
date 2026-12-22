"""Exact univariate arithmetic for the paired local model and Bell test at d=2."""
from fractions import Fraction as Q
from math import comb

import directions


def powers(a, b, p):
    """All powers through p of the element a + b sqrt(10)."""
    x, y = 1, 0
    values = [(x, y)]
    for _ in range(p):
        x, y = a*x+10*b*y, b*x+a*y
        values.append((x, y))
    return values


def polynomial(p=72):
    """Ascending integer coefficients and common denominator of E(X1 + t X3)^p."""
    if p < 2 or p % 2:
        raise ValueError("expected a positive even degree")
    coeff = [0]*(p+1)
    hist = directions.distribution()
    for (a, b, c, d), w in hist.items():
        left = powers(a, b, p)
        right = powers(c, d, p)
        # Galois symmetry checked by distribution() cancels irrational parts.
        for j, ((u, v), (x, y)) in enumerate(zip(reversed(left), right)):
            coeff[j] += w*(u*x+10*v*y)
    return [c*comb(p, j) for j, c in enumerate(coeff)], sum(hist.values())*2916**p


def evaluate(coeff, scale, x):
    """Evaluate the rational polynomial and its derivative exactly."""
    a, b = x.numerator, x.denominator
    z, deriv, t = coeff[-1], 0, 1
    for c in reversed(coeff[:-1]):
        deriv = a*deriv+z
        t *= b
        z = a*z+c*t
    return Q(z, t*scale), Q(deriv*b, t*scale)


def root_floor(q, p, digits):
    if q <= 0:
        raise ValueError("positive argument required")
    a = q.numerator*10**(p*digits)//q.denominator
    lo, hi = 0, 1 << ((a.bit_length()+p-1)//p)
    while hi-lo > 1:
        mid = (lo+hi)//2
        if mid**p <= a:
            lo = mid
        else:
            hi = mid
    return lo


def certify(digits=36):
    p = 72
    poly, scale = polynomial(p)
    lo, hi = Q(-1), Q(1)
    while evaluate(poly, scale, lo)[1] >= 0:
        lo *= 2
    while evaluate(poly, scale, hi)[1] <= 0:
        hi *= 2
    for _ in range(4*digits+16):
        mid = (lo+hi)/2
        if evaluate(poly, scale, mid)[1] < 0:
            lo = mid
        else:
            hi = mid
    val, der = evaluate(poly, scale, lo)
    if not der < 0 <= evaluate(poly, scale, hi)[1]:
        raise ArithmeticError("failed to isolate the derivative root")
    # Convexity places the minimum above the tangent at lo evaluated at hi.
    low = val+der*(hi-lo)
    if lo*10**digits//1 != hi*10**digits//1:
        raise ArithmeticError("increase the number of bisections")
    out = [lo*10**digits//1]
    for factor in (Q(1), Q(100, 169)**p, Q(2**18)):
        x = root_floor(factor*low, p, digits)
        if x != root_floor(factor*val, p, digits):
            raise ArithmeticError("insufficient precision for root")
        out.append(x)
    return tuple(out)


if __name__ == "__main__":
    for name, value in zip(("y3", "T2", "local", "Bell"), certify()):
        print(f"floor(10^36 * {name}) = {value}")
