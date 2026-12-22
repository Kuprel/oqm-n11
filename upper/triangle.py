"""Exact dual certificate for odd sign autocorrelations on S^2."""

from fractions import Fraction as F
from math import comb


def legendre(n):
    """Monomial coefficients of P_n in ascending order."""
    out = [F(0)] * (n + 1)
    for i in range(n // 2 + 1):
        out[n - 2 * i] = F((-1) ** i * comb(n, i) * comb(2 * n - 2 * i, n), 2**n)
    return out


def hemisphere(l):
    """Squared norm of the degree-l block of sign(z) for odd l."""
    jump = legendre(l - 1)[0] - legendre(l + 1)[0]
    return jump**2 / (2 * l + 1)


def moment(l, j):
    """Pair 2 P_l(t) - P_l(2t^2 - 1) with t^(2j+1) on [0,1]."""
    ans = F(0)
    for r, c in enumerate(legendre(l)):
        if c:
            ans += 2 * c / (2 * j + r + 2)
            # In the second term x = 2 t^2 - 1.
            for k in range(j + 1):
                if (r + k) % 2 == 0:
                    ans -= c * comb(j, k) / (2 ** (j + 1) * (r + k + 1))
    return ans


def positive_floor(b, depth):
    """Lower bound from the Bernstein coefficients, subdividing as needed."""
    if min(b) > 0 or depth == 0:
        return min(b)
    left, right = [b[0]], [b[-1]]
    while len(b) > 1:
        b = [(x + y) / 2 for x, y in zip(b, b[1:])]
        left.append(b[0])
        right.append(b[-1])
    return min(positive_floor(left, depth - 1), positive_floor(right[::-1], depth - 1))


def certify(beta):
    """Return a support bound, a polynomial H and a strict lower bound on H."""
    n = len(beta) - 1
    if n < 0 or any(type(x) not in (int, F) for x in beta):
        raise ValueError("expected rational weights for odd degrees")
    T = [[moment(2 * i + 1, j) for j in range(n + 1)] for i in range(n + 1)]
    h = [F(0)] * (n + 1)
    for i in reversed(range(n + 1)):
        h[i] = (beta[i] - sum(x * y for x, y in zip(T[i], h))) / T[i][i]
    for row, value in zip(T, beta):
        if sum(x * y for x, y in zip(row, h)) != value:
            raise ArithmeticError("triangle moments do not match")
    b = [
        sum(h[j] * comb(i, j) / comb(n, j) for j in range(i + 1)) for i in range(n + 1)
    ]
    floor = positive_floor(b, 8)
    if floor <= 0:
        raise ArithmeticError("nonnegativity of H not certified")
    budget = sum(c / (2 * j + 2) for j, c in enumerate(h))
    if budget != sum(c * hemisphere(2 * i + 1) for i, c in enumerate(beta)):
        raise ArithmeticError("hemisphere check failed")
    return budget, h, floor
