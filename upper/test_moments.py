"""Direct sign-list and rational checks for the polygon calculation."""

from fractions import Fraction as F
from itertools import product
from math import cos, pi
import unittest

import moments as m


def direct(key, weights):
    n = int(key[1:])
    offset = int(key[0] == "d")
    cut = (n - 1) // 2
    words = [a + tuple(-x for x in a) for a in product((-1, 1), repeat=n)]
    top = None
    for a in words:
        for b in words if key[0] != "s" else [a]:
            value = 0
            for i in range(n):
                for k, w in enumerate(weights[:cut], 1):
                    value += w * (a[i] * a[i + k] + b[i] * b[i + k])
                for k, w in enumerate(weights[cut:]):
                    value += w * (a[i] * b[i + k] + b[i] * a[i + k + offset])
            top = value if top is None else max(top, value)
    return F(top, 2 * n * m.UNIT)


class MomentTests(unittest.TestCase):
    def test_exhaustive_small(self):
        for key, coeff in (
            ("s6", [-3, 4]),
            ("b5", [3, -2, 7, -5, 4]),
            ("d6", [2, 6, 3, -1, 8]),
            ("d5", [5, -4, 3, -2]),
            ("b6", [1, -6, 7, -8, -3]),
        ):
            with self.subTest(key=key):
                self.assertEqual(m.maximum(key, coeff), direct(key, coeff))

    def test_rotation(self):
        for n in (4, 5):
            for w in range(2**n):
                for k in range(-n, n + 1):
                    self.assertEqual(m.rotate(m.rotate(w, n, k), n, -k), w)
                    self.assertEqual(
                        m.rotate(w, n, k + n), m.rotate(w, n, k) ^ (2**n - 1)
                    )

    def test_roots(self):
        self.assertEqual(m.cosine(F(1, 3)) + 1, m.SCALE // 2)
        a = m.cosine(F(1, 4))
        self.assertLess(2 * a * a, m.SCALE**2)
        self.assertGreater(2 * (a + 1) ** 2, m.SCALE**2)
        for q in range(3, 27):
            for k in range(1, (q + 1) // 2):
                self.assertAlmostEqual(
                    m.cosine(F(k, q)) / m.SCALE, cos(pi * k / q), places=14
                )

    def test_polynomial_enclosures(self):
        odds, tail = m.modes(F(1, 3))
        p, q = F(1), F(1, 2)
        for n in range(1, m.LAST + 30):
            if n <= m.LAST and n % 2:
                self.assertLessEqual(abs(m.SCALE * q - odds[n // 2]), m.error(n))
            if n >= m.LAST:
                self.assertLessEqual(abs(m.SCALE * q), tail)
            p, q = q, ((2 * n + 1) * q / 2 - n * p) / (n + 1)

    def test_all_polygons(self):
        old, new = m.run()
        self.assertLess(old, F(".691272088521"))
        self.assertLess(new, F(".691272049647"))


if __name__ == "__main__":
    unittest.main()
