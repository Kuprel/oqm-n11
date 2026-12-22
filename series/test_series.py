"""Arithmetic checks independent of the analytical enclosure theorem."""
import gzip
import hashlib
import sys
import unittest
from fractions import Fraction as Q
from itertools import product
from math import comb
from pathlib import Path

import directions
import witness
import moments as m


def scalar_det_mod(values, size, prime):
    """Eliminate a dense Hankel matrix modulo a prime, without condensation."""
    a = [[values[i+j] % prime for j in range(size)] for i in range(size)]
    det = 1
    for i in range(size):
        j = next((j for j in range(i, size) if a[j][i]), None)
        if j is None:
            return 0
        if j != i:
            a[i], a[j] = a[j], a[i]
            det = -det
        det = det*a[i][i] % prime
        inv = pow(a[i][i], -1, prime)
        for j in range(i+1, size):
            s = a[j][i]*inv % prime
            for k in range(i+1, size):
                a[j][k] = (a[j][k] - s*a[i][k]) % prime
    return det


def read_data():
    data = gzip.decompress(Path(__file__).with_name("d2.txt.gz").read_bytes())
    if hashlib.sha256(data).hexdigest() != (
            "dccf6c5f26ae35994e9e750cae195453173094163e13b02d2ee4069a11c29b5a"):
        raise ValueError("unexpected determinant data")
    # The hash-checked last line has two integers of about 78,000 digits.
    old = sys.get_int_max_str_digits() if hasattr(sys, "get_int_max_str_digits") else None
    try:
        if old is not None:
            sys.set_int_max_str_digits(100000)
        lines = data.splitlines()
        return int(lines[0]), list(map(int, lines[1:-1])), tuple(map(int, lines[-1].split(b"/")))
    finally:
        if old is not None:
            sys.set_int_max_str_digits(old)


class TestMoments(unittest.TestCase):
    def test_normalization(self):
        for d in range(1, 8):
            self.assertEqual(m.block(d, 1, 0, 0, 0), 1)
            for i in range(d+1):
                self.assertEqual(m.block(d, 1, 2*i, 0, 0), Q(1, 2*i+1))
                self.assertEqual(m.block(d, 1, 0, 0, 2*i), Q(1, 2*i+1))
            for j in range(1, d+1):
                self.assertEqual(sum(m.legendre(j)), 1)

    def test_first(self):
        # Fold to the four points on the top ring. The integer kernel
        # 3 times the dot product is 1 + twice the longitude cosine.
        signs = list(product((-1, 1), repeat=4))
        scores = [sum((3, 1, -1, 1)[(i-j) % 4]*s[i]*t[j]
                      for i in range(4) for j in range(4)) for s in signs for t in signs]
        actual = Q(sum(x**8 for x in scores), 256*16**8)
        self.assertEqual(actual, Q(14313, 262144))
        self.assertEqual(m.ratio(1, 4), actual)

    def test_second(self):
        self.assertEqual(m.ratio(2, 1), Q(3851, 121824))
        self.assertEqual(m.ratio(2, 2),
                         Q(45291792508183482026909, 12745265788201816219051008))

    def test_grid_vs_partitions(self):
        # Separate field calculation for every raw moment through degree 4.
        hist = directions.distribution()
        self.assertEqual(len(hist), 2726)
        for n in [0, 2, 4]:
            for j in range(n+1):
                numerator = 0
                for (a, b, c, d), w in hist.items():
                    x, y = 1, 0
                    for u, v in [(a, b)]*(n-j)+[(c, d)]*j:
                        x, y = u*x+10*v*y, v*x+u*y
                    numerator += w*x
                self.assertEqual(m.raw((n-j, j)), Q(numerator, 65536*2916**n))

    def test_full_order(self):
        scale, values, (num, den) = read_data()
        self.assertEqual(len(values), 257)
        for prime in [1000000007, 1000000009, 998244353]:
            top = scalar_det_mod(values, 129, prime)
            minor = scalar_det_mod(values[2:], 128, prime)
            self.assertNotEqual(den*scale*minor % prime, 0)
            self.assertEqual(top*den % prime, minor*scale*num % prime)
        b = 710622998687744488184377076226976859
        target = num*10**(36*256)
        self.assertTrue(den*b**256 <= target < den*(b+1)**256)

    def test_paired_certificates(self):
        for p in (2, 4):
            poly, scale = witness.polynomial(p)
            for j, value in enumerate(poly):
                self.assertEqual(Q(value, scale), comb(p, j)*m.raw((p-j, j)))
            x = Q(-3, 7)
            val, der = witness.evaluate(poly, scale, x)
            self.assertEqual(val, sum(a*x**i for i, a in enumerate(poly))/scale)
            self.assertEqual(der, sum(i*a*x**(i-1) for i, a in enumerate(poly) if i)/scale)
        self.assertEqual(witness.certify(), (
            -252438789800866465067987360750021928,
            684175877111127778881333795487981126,
            404837797107176200521499287270994749,
            813626820973780488527952329990453536))

    def test_legendre_multiplier(self):
        for d in range(1, 18):
            h = d+1
            norm = sum((2*j+1)*(h-j)**2 for j in range(h))
            first = sum(2*(j+1)*(h-j)*(h-j-1) for j in range(h))
            self.assertEqual(6*norm, h*(h+1)*(h*h+h+1))
            self.assertEqual(Q(first, norm), Q(d*(d+3), d*d+3*d+3))
            order = 4*d**5
            count = 2**(2*d*h*h)*comb(2*order+d-1, d-1)
            self.assertLessEqual(count, 2**(8*d**3))


if __name__ == "__main__":
    unittest.main()
