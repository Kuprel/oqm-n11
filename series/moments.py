"""Exact rational coefficients of the spherical moment series.

This is the definition implemented directly for small indices. There are
no sampled directions, Bell inequalities, numerical solvers or sign lists
in the coefficient routine. For d=2 at full order use the GMP evaluator.
"""
from fractions import Fraction as Q
from functools import lru_cache, reduce
from itertools import combinations, product
from math import comb, factorial
from operator import mul


def prod(xs):
    return reduce(mul, xs, 1)


def compositions(n, d):
    if d == 1:
        yield (n,)
    else:
        for a in range(n, -1, -1):
            for tail in compositions(n-a, d-1):
                yield (a,) + tail


def multifactorial(t):
    return prod(factorial(a) for a in t)


def rising(t, n):
    return prod(t+i for i in range(n))


@lru_cache(None)
def legendre(n):
    """Ascending coefficients of the Legendre polynomial normalized at 1."""
    return tuple(Q((-1)**((n-j)//2) * comb(n, (n-j)//2) * comb(n+j, n), 2**n)
                 if (n-j) % 2 == 0 else Q(0) for j in range(n+1))


def remainder(n, a):
    p = legendre(n)
    a = list(a) + [Q(0)]*max(0, n-len(a))
    while len(a) > n:
        s = a.pop()/p[n]
        for j in range(n):
            a[len(a)-n+j] -= s*p[j]
    return tuple(a)


def times(n, a, b):
    z = [Q(0)]*(len(a)+len(b)-1)
    for i, ai in enumerate(a):
        for j, bj in enumerate(b):
            z[i+j] += ai*bj
    return remainder(n, z)


def power(n, a, b):
    r = (Q(1),)
    while b:
        if b % 2:
            r = times(n, r, a)
        a = times(n, a, a)
        b //= 2
    return remainder(n, r)


def operator(n, a):
    columns = [remainder(n, (Q(0),)*j+tuple(a)) for j in range(n)]
    return list(map(list, zip(*columns)))


@lru_cache(None)
def weight(n):
    """Inverse of (1-z^2) P'_n(z)^2 modulo P_n."""
    p = legendre(n)
    derivative = tuple(i*p[i] for i in range(1, n+1))
    h = times(n, (1, 0, -1), times(n, derivative, derivative))
    m = operator(n, h)
    for i, row in enumerate(m):
        row.append(Q(i == 0))
    for i in range(n):
        j = next(j for j in range(i, n) if m[j][i])
        m[i], m[j] = m[j], m[i]
        m[i] = [x/m[i][i] for x in m[i]]
        for j in range(n):
            if j != i:
                m[j] = [x-m[j][i]*y for x, y in zip(m[j], m[i])]
    return tuple(row[-1] for row in m)


def circle(n, p, q):
    if p % 2 or q % 2:
        return Q(0)
    return Q(sum((-1)**(j+q//2)*comb(p, i)*comb(q, j)
                 for i in range(p+1) for j in range(q+1)
                 if (p+q-2*i-2*j) % (2*n) == 0), 2**(p+q))


@lru_cache(None)
def block(d, b, p, q, r):
    """Weighted Cartesian moment of a folded spherical quadrature rule."""
    if (p+q+r) % 2:
        raise ValueError("only antipodally even moments are used")
    if p % 2 or q % 2 or r % 2:
        return Q(0)
    n = d+1
    a = times(n, power(n, weight(n), b), power(n, (1, 0, -1), (p+q)//2))
    t = operator(n, (Q(0),)*r+a)
    return circle(n, p, q)*sum(t[i][i] for i in range(n))/n**(b-1)


@lru_cache(None)
def cumulant(n):
    if n % 2:
        return 0
    return 1-sum(comb(n-1, j-1)*cumulant(j) for j in range(2, n, 2))


@lru_cache(None)
def contractions(d, items):
    if not items:
        return Q(1)
    value = Q(0)
    n = len(items)
    for b in range(2, n+1, 2):
        for rest in combinations(range(1, n), b-1):
            indices = (0,)+rest
            exps = tuple(sum(items[i][j] for i in indices) for j in range(3))
            a = block(d, b, *exps)
            if a:
                tail = tuple(t for i, t in enumerate(items) if i not in indices)
                value += cumulant(b)*a*contractions(d, tail)
    return value


@lru_cache(None)
def expansion(degree):
    return [(t, (2*degree+1)*a*(factorial(j)//multifactorial(t)))
            for j, a in enumerate(legendre(degree)) if a
            for t in compositions(j, 3)]


@lru_cache(None)
def raw(alpha):
    if sum(alpha) % 2:
        return Q(0)
    d = len(alpha)
    z = Q(0)
    terms = [expansion(2*j+1) for j, n in enumerate(alpha) for _ in range(n)]
    for row in product(*terms):
        exponents = tuple(sorted(t for t, _ in row))
        z += prod(c for _, c in row)*contractions(d, exponents)**2
    return z


@lru_cache(None)
def poly_coeff(alpha, copies):
    if sum(alpha) % 2:
        return Q(0)
    if copies == 1:
        return raw(alpha)*rising(Q(1, 2), sum(alpha))/multifactorial(alpha)
    return sum(poly_coeff(beta, 1)*poly_coeff(tuple(x-y for x, y in zip(alpha, beta)), copies-1)
               for beta in product(*(range(x+1) for x in alpha)) if sum(beta) % 2 == 0)


@lru_cache(None)
def moment(alpha):
    d = len(alpha)
    return poly_coeff(alpha, d)*multifactorial(alpha)/rising(Q(d, 2), sum(alpha))


def determinant(matrix):
    rows = [list(r) for r in matrix]
    value = Q(1)
    for j, row in enumerate(rows):
        if row[j] <= 0:
            raise ValueError("Gram matrix must be positive definite")
        value *= row[j]
        for k in range(j+1, len(rows)):
            c = rows[k][j]/row[j]
            for i in range(j+1, len(rows)):
                rows[k][i] -= c*row[i]
    return value


def ratio(d, k):
    """Return the exact rational number B(d,k)^(2k)."""
    terms = list(compositions(k, d))
    mat = [[moment(tuple(i+j for i, j in zip(a, b))) for a in terms] for b in terms]
    return determinant(mat)/determinant([r[1:] for r in mat[1:]])


if __name__ == "__main__":
    for d, k in [(1, 4), (2, 1), (2, 2)]:
        print(d, k, ratio(d, k), flush=True)
