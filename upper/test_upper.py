import unittest
from fractions import Fraction as F

import filters
import triangle
from verify import UPPER, bisect, finish, pieces, transverse, up


def odd_columns(count):
    """Independent substitution x=2*t^2-1 via the Legendre recurrence."""
    x0, x1 = [F(1)], [F(0), F(1)]
    z0, z1 = [F(1)], [F(-1), F(0), F(2)]
    for l in range(1, 2 * count):
        if l % 2:
            yield [2 * a - b for a, b in zip(x1 + [F(0)] * l, z1)]
        a = [F(0)] + x1
        b = [-v for v in z1] + [F(0), F(0)]
        for i, x in enumerate(z1):
            b[i + 2] += 2 * x
        x0, x1 = (
            x1,
            [((2 * l + 1) * u - l * v) / (l + 1) for u, v in zip(a, x0 + [F(0)] * 2)],
        )
        z0, z1 = (
            z1,
            [((2 * l + 1) * u - l * v) / (l + 1) for u, v in zip(b, z0 + [F(0)] * 4)],
        )


class TriangleTests(unittest.TestCase):
    def test_direct_integrals(self):
        for i, coeff in enumerate(odd_columns(13)):
            for j in range(11):
                direct = sum(x / (r + 2 * j + 2) for r, x in enumerate(coeff))
                self.assertEqual(direct, triangle.moment(2 * i + 1, j))
                if i > j:
                    self.assertEqual(direct, 0)

    def test_sharp_first(self):
        cost, poly, floor = triangle.certify([1] + [0] * 10)
        self.assertEqual(cost, F(3, 4))
        self.assertEqual(poly, [F(3, 2)] + [0] * 10)
        self.assertGreater(floor, 0)

    def test_signed_weight_rejected(self):
        with self.assertRaises(ArithmeticError):
            triangle.certify([0, 1])

    def test_subdivision(self):
        # (2x-1)^2 + 1/10 has a negative middle Bernstein coefficient.
        self.assertEqual(
            triangle.positive_floor([F(11, 10), F(-9, 10), F(11, 10)], 1), F(1, 10)
        )


class ArithmeticTests(unittest.TestCase):
    def test_final_comparisons(self):
        beta = [F(".00003")] + [0] * 10
        common = [F(".999931"), F(".99804508415"), F(".001894280410")]
        extra, _, bound = finish(*common, F(".000023657796"), beta)
        self.assertEqual(extra, F(".0000225"))
        self.assertLess(bound, UPPER)
        with self.assertRaises(ArithmeticError):
            finish(*common, F(".000023657797"), beta)
        with self.assertRaises(ArithmeticError):
            finish(F(".999930"), *common[1:], 0, beta)
        with self.assertRaises(ArithmeticError):
            finish(common[0], common[1], 1, 0, beta)

    def test_signed_boxes(self):
        for x in (F(-11, 3), F(-1, 7), F(5, 9)):
            X = filters.Box.rat(x.numerator, x.denominator)
            for y in (F(1, 3), F(5, 2)):
                Y = filters.Box.rat(y.numerator, y.denominator)
                for actual, box in (
                    (x * y, X * Y),
                    (x / y, X / Y),
                    (x - y, X - Y),
                    (-x, -X),
                ):
                    self.assertLessEqual(box.lo, actual * filters.SCALE)
                    self.assertGreaterEqual(box.hi, actual * filters.SCALE)
                    self.assertLessEqual(abs(box.units() - actual * filters.Q), 1)

    def test_averaged_transverse(self):
        lo, w, d = 23, 11, 37
        vals = [F(*transverse(lo, w, d, i)) for i in range(filters.DEG + 1)]
        self.assertEqual(
            sum(vals) / len(vals), 1 - F((lo + w) ** 3 - lo**3, 3 * w * d * d)
        )
        self.assertEqual(up(9, 4), 3)
        self.assertEqual(up(12, 4), 3)

    def test_partition(self):
        self.assertEqual(bisect([8, -4, 4]), ([8, 2, 1], [1, 0, 4]))
        for inside in (False, True):
            cur = F(filters.CUT, filters.UNIT) if inside else F(0)
            for lo, w, d, _ in pieces([[1]], inside, 32):
                self.assertEqual(cur, F(lo, d))
                cur += F(w, d)
            self.assertEqual(cur, 1 if inside else F(filters.CUT, filters.UNIT))


if __name__ == "__main__":
    unittest.main()
