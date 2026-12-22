"""Regression tests for the free cell patterns. Standard library only."""

import json
from math import asin, cos, fsum, pi, sin, sqrt
import unittest

import verify as v
import verify_cells as cells

N, H = cells.N, cells.H


def functions(raw, count):
    """The first few functions, as lists of (sign at the equator, heights) over the sectors."""
    out = []
    for line in raw.splitlines()[1 : 2 * count + 1]:
        x, at, rows = list(map(int, line.split())), 0, []
        while at < len(x):
            rows.append((x[at], x[at + 2 : at + 2 + x[at + 1]]))
            at += 2 + x[at + 1]
        out.append(rows)
    return out


def moment(rows):
    """Mean of f(x) x over the sphere from the antiderivatives, both halves by oddness."""
    total = [[], [], []]
    width = 2 * sin(pi / N)
    for j, (s, k) in enumerate(rows):
        t = [i / H for i in (0, *k, H)]
        flat = [z * z / 2 for z in t]
        side = [(z * sqrt(1 - z * z) + asin(z)) / 2 for z in t]
        a = sum(s * (-1) ** i * (flat[i + 1] - flat[i]) for i in range(len(t) - 1))
        b = sum(s * (-1) ** i * (side[i + 1] - side[i]) for i in range(len(t) - 1))
        total[0].append(a * 2 * pi / N)
        total[1].append(b * width * cos(2 * pi * j / N))
        total[2].append(b * width * sin(2 * pi * j / N))
    return [fsum(x) / (2 * pi) for x in total]


class CellTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.raw, cls.count = cells.patterns()
        cls.rows = cells.intervals(cells.unpack("coefficients.txt.xz"), cls.count)

    def test_shape(self):
        text = self.raw.splitlines()
        self.assertEqual(len(text), 2 * self.count + 1)
        for column in zip(*self.rows):
            self.assertTrue(0 < sum(e for _, _, e in column) <= v.PROFILE_UNIT)
            self.assertTrue(all(max(-a, b) >= 0 and b - a < 10**5 for a, b, _ in column))

    def test_first_degree_by_direct_integration(self):
        f = functions(self.raw, 25)
        for i in range(25):
            a, b = moment(f[2 * i]), moment(f[2 * i + 1])
            product = 3 * sum(x * y for x, y in zip(a, b))
            energy = 1.5 * sum(x * x + y * y for x, y in zip(a, b))
            low, high, floor = (z / v.PROFILE_UNIT for z in self.rows[0][i])
            self.assertTrue(low - 1e-13 < product < high + 1e-13)
            self.assertTrue(floor - 1e-13 < energy < floor + 1e-10)

    def test_product_bounded_by_energy(self):
        # |c_n| <= e_n, up to the widths of the intervals
        for row in self.rows:
            for a, b, e in row:
                self.assertLessEqual(max(a, -b), e + 10**5)

    def test_changed_data_is_rejected(self):
        saved = dict(cells.PINS)
        try:
            cells.PINS["law.json"] = "0" * 64
            with self.assertRaises(ValueError):
                cells.check()
            cells.PINS.update(saved)
            cells.PINS["endpoint"] += 1
            with self.assertRaises(ValueError):
                cells.check()
        finally:
            cells.PINS.update(saved)

    def test_law(self):
        law = json.loads((cells.DATA / "law.json").read_text())
        self.assertEqual(len(law["weights"]), self.count)
        self.assertTrue(all(type(w) is int and w > 0 for w in law["weights"] + law["profile"]))
        self.assertTrue(all(0 < t <= law["scale"] for t in law["points"]))


if __name__ == "__main__":
    unittest.main()
