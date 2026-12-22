"""Outward enclosures for the Gauss rule and angular polynomials."""

from decimal import Decimal, localcontext
from math import comb, cos, pi
from triangle import legendre

SCALE = 10**150
Q = 10**24
DEG = 138
CUT = 996494
UNIT = 10**6
RHO = 898
C = (
    -677120330488512,
    483849243727984,
    -249662042304690,
    85138888812188,
    -7551814167267,
    -9832431134753,
    4823648804361,
    -1709154049270,
    2285278736,
    -1344034909000,
)


class Box:
    """Closed interval [lo, hi] / SCALE with integral endpoints."""

    def __init__(self, lo, hi):
        if type(lo) is not int or type(hi) is not int or lo > hi:
            raise ArithmeticError("invalid endpoints")
        self.lo, self.hi = lo, hi

    @staticmethod
    def rat(a, b=1):
        if b <= 0:
            raise ValueError("bad denominator")
        return Box(a * SCALE // b, -((-a * SCALE) // b))

    def __add__(self, b):
        if type(b) is int:
            b = Box.rat(b)
        return Box(self.lo + b.lo, self.hi + b.hi)

    __radd__ = __add__

    def __neg__(self):
        return Box(-self.hi, -self.lo)

    def __sub__(self, b):
        return self + (-b)

    def __rsub__(self, a):
        return (-self) + a

    def __mul__(self, b):
        if type(b) is int:
            x, y = self.lo * b, self.hi * b
            return Box(min(x, y), max(x, y))
        products = [x * y for x in (self.lo, self.hi) for y in (b.lo, b.hi)]
        return Box(min(products) // SCALE, -((-max(products)) // SCALE))

    __rmul__ = __mul__

    def __truediv__(self, b):
        if type(b) is int and b > 0:
            return Box(self.lo // b, -((-self.hi) // b))
        if b.lo <= 0:
            raise ArithmeticError("need a strictly positive denominator")
        return self * Box(SCALE**2 // b.hi, -((-(SCALE**2)) // b.lo))

    def units(self):
        """Return z with |z - Q*x| <= 1 throughout this interval."""
        z = ((self.lo + self.hi) * Q + SCALE) // (2 * SCALE)
        if (z - 1) * SCALE > self.lo * Q or (z + 1) * SCALE < self.hi * Q:
            raise ArithmeticError("interval too wide")
        return z


def polys(t, one):
    p = [one, t]
    for j in range(1, 70):
        p.append(((2 * j + 1) * t * p[-1] - j * p[-2]) / (j + 1))
    return p


def gauss():
    """Newton proposes brackets. Opposite P70 signs and symmetry count all roots."""
    nodes = []
    previous = 0
    moment = Box.rat(0)
    for j in range(35, 0, -1):
        with localcontext() as ctx:
            ctx.prec = 128
            t = Decimal(cos(pi * (j - 0.25) / 70.5))
            for _ in range(9):
                p = polys(t, Decimal(1))
                t -= (1 - t * t) * p[70] / (70 * (p[69] - t * p[70]))
            z = int(t * 10**104)
        l, r = Box.rat(z - 1, 10**104), Box.rat(z + 2, 10**104)
        if not previous < l.lo < r.hi < SCALE:
            raise ArithmeticError("nonpositive or overlapping brackets")
        pl = polys(l, Box.rat(1))[70]
        pr = polys(r, Box.rat(1))[70]
        if not (pl.hi < 0 < pr.lo or pr.hi < 0 < pl.lo):
            raise ArithmeticError("root not bracketed")
        previous = r.hi
        s = Box(l.lo, r.hi)
        p = polys(s, Box.rat(1))
        # Ordinary weight for dt, using P70(s)=0.
        wt = (1 - s * s) * 2 / (70**2 * p[69] * p[69])
        moment += wt * s
        nodes.append(p)
    if 3 * moment.hi**2 * 100000 >= 75025 * SCALE**2:
        raise ArithmeticError("Gauss first moment exceeded")
    return nodes[-1]


def multipliers(p):
    """Integrate P_l(t) q(t)^2 using products in the Legendre basis.

    The reproducing kernel q(t)=sum (2j+1)P_j(s)P_j(t) for j<70 is a
    nonzero multiple of P70(t)/(t-s) by Christoffel-Darboux.
    """
    zero = Box.rat(0)
    q = [(2 * j + 1) * p[j] for j in range(70)]
    norm = sum(a * b for a, b in zip(q, p))
    last, now = [zero] * len(q), q
    mu = []
    for l in range(1, 22):
        # Multiply the previous expansion by t and use Bonnet's recurrence.
        prod = [zero] * (len(now) + 1)
        for j, v in enumerate(now):
            if j:
                prod[j - 1] += v * j / (2 * j + 1)
            prod[j + 1] += v * (j + 1) / (2 * j + 1)
        prev = last + [zero] * (len(prod) - len(last))
        last, now = (
            now,
            [((2 * l - 1) * a - (l - 1) * b) / l for a, b in zip(prod, prev)],
        )
        if l % 2:
            mu.append(sum(a * b for a, b in zip(now, p[:70])) / norm)
    if mu[0].hi < p[1].lo or mu[0].lo > p[1].hi:
        raise ArithmeticError("first filter identity failed")
    return mu[1:]


def monomials(values, start):
    out = [Box.rat(0)] * (DEG + 1)
    for j, z in enumerate(values):
        for k, c in enumerate(legendre(2 * j + start)):
            if c:
                out[k] += z * c.numerator / c.denominator
    return out


def split_at_cut(a, upper):
    b = [z / comb(DEG, j) for j, z in enumerate(a)]
    b = [sum(b[j] * comb(i, j) for j in range(i + 1)) for i in range(DEG + 1)]
    out = []
    while b:
        out.append(b[-1 if upper else 0].units())
        b = [((UNIT - CUT) * x + CUT * y) / UNIT for x, y in zip(b, b[1:])]
    return out[::-1] if upper else out


def prepare(data):
    if [len(v) for v in data] != [69, 70, 69] or any(
        type(x) is not int for v in data for x in v
    ):
        raise ValueError("malformed angular polynomials")
    k, a, e = [[Box.rat(z, 10**16) for z in v] for v in data]
    roots = gauss()
    s = roots[1]
    rho = Box.rat(RHO, 1000)
    kap = (1 - rho) / (s * s)
    a[0] = 1 - (rho + kap / 3) * k[0] - kap * k[1] * 2 / 15
    K, A, E = monomials(k, 0), monomials(a, 0), monomials(e, 1)
    X = [
        A[j] + (rho - s) * K[j] + (kap * K[j - 2] if j >= 2 else 0)
        for j in range(DEG + 1)
    ]
    Y = [E[j] + (kap * K[j - 1] if j else 0) for j in range(DEG + 1)]
    cap = [split_at_cut(v, True) for v in (K, A, E)]
    outside = [split_at_cut(v, False) for v in (K, X, Y)]
    nu, eta = [], []
    for c, m in zip(C, multipliers(roots)):
        z = Box.rat(abs(c), 10**15)
        f = k[0] * m
        nu.append((z * (1 - f)).units())
        eta.append((z * f).units())
    if len(nu) != 10 or max(map(abs, nu + eta + [s.units()])) > Q:
        raise ArithmeticError("filter coefficients outside error budget")
    return cap, outside, s.units(), nu, eta
