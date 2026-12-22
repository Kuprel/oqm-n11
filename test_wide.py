"""Regression tests for the longer projection table and the zonal mixture."""

from fractions import Fraction as F
import io
import unittest

import cross_wide
import limit_wide as limit
import strip
import verify as v
import verify_wide as wide
from wide import zones


class WideTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.law = wide.read("law.json", wide.LAW)
        cls.projections = wide.read("zones.json", wide.ZONES)

    def test_sector_extension(self):
        rows = wide.sectors()
        self.assertEqual(len(rows), 1024)
        for row in rows:
            self.assertEqual(len(row), 178)
            self.assertEqual(row[0], row[86])
        for col in zip(*rows):
            self.assertTrue(0 < sum(s[2] for s in col) <= wide.S)

    def test_law(self):
        a = self.law
        self.assertEqual(len(a["points"]), 84)
        self.assertEqual(a["points"][-1], 10**16)
        self.assertEqual(len(a["ids"]), 156)
        self.assertEqual(len(a["waves"]), 158)
        self.assertEqual(len(a["bands"]), 3)
        total = sum(map(sum, a["rows"])) + sum(h for _, h, _ in a["waves"])
        self.assertEqual(total, 1000000000000000023)
        self.assertEqual(sum(map(sum, a["baseline"])), 999999999999999865)
        for sign, wt, x in a["waves"]:
            self.assertIn(sign, (-1, 1))
            self.assertGreater(wt, 0)
            self.assertLessEqual(len(x), 512)
            self.assertTrue(2**22 > x[0] > x[-1] > 0)
            self.assertEqual(sorted(set(x), reverse=True), x)

    def test_low_modes_by_direct_integration(self):
        # Antiderivatives at the endpoints, independent of the recurrence.
        def integral(knots, primitive):
            x = [F(1)] + [F(h, 2**22) for h in knots] + [F(0)]
            return sum(
                (-1) ** i * (primitive(a) - primitive(b))
                for i, (a, b) in enumerate(zip(x, x[1:]))
            )

        for pts, table in zip(self.law["bands"], self.projections["bands"]):
            for j, fn in enumerate(
                (lambda x: x**2 / 2, lambda x: (5 * x**4 - 6 * x**2) / 8)
            ):
                a, b = [integral(s, fn) for s in pts]
                lo, hi, e = table[j]
                c = (4 * j + 3) * wide.S
                self.assertLessEqual(lo, c * a * b)
                self.assertGreaterEqual(hi, c * a * b)
                self.assertLessEqual(e, c * (a * a + b * b) / 2)
        # The first degree of the alternating group from all 42,213 jumps.
        w = sum(m for _, m, _ in self.law["waves"])
        z = sum(
            sign * m * integral(x, lambda t: t**2 / 2) ** 2
            for sign, m, x in self.law["waves"]
        )
        lo, hi = self.projections["waves"][0]
        self.assertLessEqual(lo, 3 * wide.S * z / w)
        self.assertGreaterEqual(hi, 3 * wide.S * z / w)

    def test_zonal_interval_errors(self):
        self.assertEqual(zones.square(-2, 3), (0, 9))
        self.assertEqual(zones.outer(-1, 1, 3), [-v.ceil(wide.S, 3), v.ceil(wide.S, 3)])
        with self.assertRaises(ArithmeticError):
            zones.interval(io.BytesIO(b"31 16\n"))

    def test_tail_units(self):
        # Losing the output scale on either ordinary tail must stop the replay.
        for full, terms in wide.EXPECTED.items():
            for j in [2, 3]:
                values = list(terms)
                values[j] = v.ceil(values[j], v.UNIT)
                with self.assertRaisesRegex(ValueError, "coefficient or tail mismatch"):
                    wide.confirm(full, tuple(values))
        self.assertGreater(wide.BASELINE, strip.MARGIN)

    def test_continuous_limit(self):
        self.assertEqual(limit.run(), (625, 18))

    def test_class_exclusions(self):
        with self.assertRaisesRegex(ValueError, "large first"):
            limit.wave_check([[1, 2, []]])
        with self.assertRaisesRegex(ValueError, "functional"):
            list(limit.models([limit.DEN, 69 * limit.DEN // 100 + 1] + [0] * 1022))

    def test_long_strip(self):
        column = list(limit.strip_column())
        self.assertEqual(len(column), 1024)
        self.assertEqual(column[:512], list(strip.column()))

    def test_two_meshes(self):
        for full in (False, True):
            self.assertEqual(wide.evaluate(full), cross_wide.cross(full))


if __name__ == "__main__":
    unittest.main()
