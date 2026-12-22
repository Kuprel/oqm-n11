"""Structural checks and negative tests for the independent response data."""
import hashlib
from fractions import Fraction
import unittest

import cross_response as alternate
import verify
import verify_response as response


class ResponseTests(unittest.TestCase):
    def setUp(self):
        self.data, self.rows = response.inputs()

    def test_shape_and_mass(self):
        self.assertEqual(len(self.rows), 512)
        self.assertTrue(all(len(layer) == 154 for layer in self.rows))
        self.assertEqual(len(self.data["points"]), 120)
        weights = self.data["rows"]
        self.assertEqual(sum(map(sum, weights)), 999999999999999944)
        self.assertEqual(sum(x > 0 for row in weights for x in row), 2928)
        distinct = {tuple(a+b) for a, b in zip(self.data["f"], self.data["g"])}
        self.assertEqual(len(distinct), 154)

    def test_heights(self):
        for x in (-128, 128, 2.5, True):
            self.data["g"][0][0] = x
            with self.assertRaises(ValueError):
                response.validate(self.data)

    def test_no_pair_without_mass(self):
        self.data["rows"][3] = [0]*len(self.data["points"])
        with self.assertRaises(ValueError):
            response.validate(self.data)

    def test_truncated_law(self):
        self.data["rows"].pop()
        with self.assertRaises(ValueError):
            response.validate(self.data)

    def test_digest_rejects_edit(self):
        src = b"1 2 3"
        with self.assertRaises(ValueError):
            response.pinned(src + b"4", hashlib.sha256(src).hexdigest())

    def test_character_weights(self):
        b = response.character_weights()
        self.assertEqual(len(b), 4001)
        self.assertGreater(min(b), 0)
        self.assertEqual(b[0], 8002*(2*8003**2+3*8002))
        first, last = verify.rotation(b)[::3999]
        self.assertEqual(first[0], sum(t*t for t in b)-b[0]**2
                         + 2*sum(x*y for x, y in zip(b, b[1:])))
        self.assertEqual(last[0], b[-1]**2+2*b[-1]*b[-2])

    def test_binary_grid(self):
        for t in (Fraction(-5, 6), Fraction(0), Fraction(999, 1000), Fraction(1)):
            values = alternate.polynomial(t.numerator, t.denominator)
            a, b = Fraction(1), t
            for n in range(1, 100):
                if n % 2:
                    self.assertLessEqual(abs(next(values)-alternate.GRID*b), n*(n+1)//2)
                a, b = b, ((2*n+1)*t*b-n*a)/(n+1)

    def test_reciprocal_and_gain(self):
        self.assertLess(verify.UNIT*10**9, response.MARGIN*1445146383)
        self.assertEqual(response.MARGIN-691955446332438414673519, 15977464814781564009)


if __name__ == "__main__":
    unittest.main()
