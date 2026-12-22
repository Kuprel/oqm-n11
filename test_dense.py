"""Check the dense response data and the far-degree estimates."""

from fractions import Fraction as F
import json
import unittest

import cross_dense
import fixed_shapes as shapes
import strip
import verify
import verify_dense as dense


def exact_legendre(x, n):
    p = [F(1), x]
    for j in range(2, n + 1):
        p.append(((2 * j - 1) * x * p[-1] - (j - 1) * p[-2]) / j)
    return p


class TailTests(unittest.TestCase):
    def test_energy_bounds_later_degrees(self):
        for x in (F(2, 5), F(23, 25), F(999, 1000)):
            p = exact_legendre(x, 100)
            for n in (3, 7, 21, 49):
                q = [int(v * verify.FIX) for v in p[1 : n + 1 : 2]]
                cap = dense.envelope(x.numerator, x.denominator, q)
                self.assertLessEqual(cap, verify.FIX)
                self.assertTrue(all(abs(y) * verify.FIX <= cap for y in p[n:]))

    def test_independent_angle_bound(self):
        for delta in (36000, 44000, 300000):
            values, far = dense.constraint(delta)
            direct = cross_dense.chain(delta)
            self.assertLess(far, 3 * verify.FIX)
            self.assertGreaterEqual(far * cross_dense.GRID, direct[-1] * verify.FIX)
            for v, w in zip(values, direct):
                self.assertLess(
                    abs(v * cross_dense.GRID - w * verify.FIX), 10**9 * cross_dense.GRID
                )

    def test_unpriced_tail_keeps_units(self):
        # With half the projection energy left, a peak of 2/3 costs 1/3.
        rows = [[(0, 0, verify.PROFILE_UNIT // 2)]]
        costs = [[0, 2]]
        den = 3 * verify.PROFILE_UNIT
        self.assertEqual(dense.sharpen(rows, costs, den, [[]]), (verify.UNIT + 2) // 3)

    def test_envelope_rejects_singular_arguments(self):
        for t in (0, 1):
            with self.assertRaises(ValueError):
                dense.envelope(t, 1, [1, 1])


class StripTests(unittest.TestCase):
    def test_projection_identities(self):
        t = F(9, 2048)
        c = list(strip.column())
        self.assertEqual(len(c), 512)
        self.assertEqual(c, list(strip.independent_column()))
        exact = [
            3 * (F(1, 2) - t**2) ** 2,
            7 * (-F(1, 8) - F(5, 4) * t**4 + F(3, 2) * t**2) ** 2,
        ]
        for x, (lo, hi, energy) in zip(exact, c):
            self.assertLessEqual(lo, x * strip.SCALE)
            self.assertLessEqual(x * strip.SCALE, hi)
            self.assertEqual(lo, energy)

    def test_outside_fixed_family(self):
        dual = json.loads((dense.DATA / "functional.json").read_text())
        numerator = sum(min(l * d, h * d) for (l, h, _), d in zip(strip.column(), dual))
        score = F(numerator, strip.SCALE * shapes.DEN)
        self.assertGreater(score, F(69220053, 10**8))
        self.assertGreater(score, F(shapes.LIMIT, 10**8))

    def test_extended_law(self):
        law, rows, prices = strip.inputs()
        self.assertEqual(len(rows[0]), 179)
        self.assertEqual(len(prices), 179)
        self.assertEqual(prices[-1], [])
        self.assertEqual(sum(map(sum, law["rows"])), 9999999999999999629)
        self.assertEqual(sum(law["rows"][-1]), 18188736732106)
        self.assertEqual(sum(x > 0 for w in law["rows"] for x in w), 4042)
        self.assertGreater(strip.MARGIN, dense.MARGIN)


class DenseTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.data, cls.rows, cls.prices = dense.inputs()

    def test_dimensions(self):
        data = self.data
        self.assertEqual((len(self.rows), len(self.rows[0])), (512, 178))
        self.assertEqual(len(data["points"]), 102)
        self.assertEqual(sum(map(sum, data["rows"])), 999999999999999914)
        self.assertEqual(sum(x > 0 for w in data["rows"] for x in w), 4026)
        self.assertEqual(len({tuple(f + g) for f, g in zip(data["f"], data["g"])}), 177)
        self.assertEqual(data["f"][0], data["f"][86])
        self.assertEqual(data["g"][0], data["g"][86])
        self.assertNotEqual(data["rows"][0], data["rows"][86])
        for row in self.rows:
            self.assertEqual(row[0], row[86])
        self.assertEqual(sum(map(len, self.prices)), 534)

    def test_functional_domain(self):
        for leading, trailing in ((shapes.DEN - 1, 0), (shapes.DEN, -shapes.DEN - 1)):
            with self.assertRaises(ValueError):
                shapes.model(self.rows, [leading] + [0] * 510 + [trailing])
        with self.assertRaises(ArithmeticError):
            shapes.certify(self.rows, [shapes.DEN] + [0] * 511)

    def test_polynomial_rounding(self):
        for a in (0, 1, 23, 25):
            values = shapes.polynomial(a, 25)
            exact = exact_legendre(F(a, 25), 51)
            for n in range(1, 52, 2):
                err = abs(exact[n] * shapes.MESH - values[n // 2])
                self.assertLessEqual(err, n * (n + 1) // 2)

    def test_continuous_latitudes(self):
        dual = json.loads((dense.DATA / "functional.json").read_text())
        self.assertEqual(shapes.certify(self.rows, dual), (284, 16))

    def test_height_domain(self):
        for h in (512, -512, 0.5, False):
            data = dict(self.data)
            data["g"] = [[h] + data["g"][0][1:]] + data["g"][1:]
            with self.assertRaises(ValueError):
                dense.validate(data, self.prices)

    def test_invalid_prices(self):
        for item in ((0, 1), (1, -1), (2, 0.5), (10**12, 0)):
            with self.assertRaises(ValueError):
                dense.validate(self.data, [[item]] + self.prices[1:])

    def test_energy_budget(self):
        for col in zip(*self.rows):
            total = sum(row[2] for row in col)
            self.assertTrue(0 < total <= verify.PROFILE_UNIT)


if __name__ == "__main__":
    unittest.main()
