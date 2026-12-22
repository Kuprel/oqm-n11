"""Small independent tests for the certificate arithmetic."""
import unittest
from fractions import Fraction
import verify as v


class IntegerChecks(unittest.TestCase):
    def test_filter_against_direct_sum(self):
        # Short sparse sequence supported at both ends of the 4001-vector.
        data = {0: 7, 1: 3, 4: 2, 16: 13, 52: 6, 3999: 9, 4000: 11}
        b = [data.get(i, 0) for i in range(4001)]
        mass = sum(x*x for x in data.values())
        for n, (num, den) in zip(v.DEGREES, v.rotation(b)):
            self.assertEqual(den, (2*n+1)*mass)
            self.assertEqual(num, sum(x*y for i, x in data.items() for j, y in data.items()
                                      if abs(i-j) <= n <= i+j))

    def test_legendre_and_sign_errors(self):
        def values(t):
            a, b = Fraction(1), t
            yield t
            for n in range(2, 151):
                a, b = b, ((2*n-1)*t*b-(n-1)*a)/n
                if n % 2:
                    yield b
        for p, q in [(-1, 1), (1, 1), (0, 1), (-3, 7), (10**12-50000, 10**12)]:
            for n, actual, rounded in zip(v.DEGREES, values(Fraction(p, q)), v.legendre(p, q)):
                self.assertLessEqual(abs(actual*v.FIX-rounded), n*(n+1)//2)
        t = Fraction(10**12-50000, 10**12)
        for a, b, upper in zip(values(t), values(2*t*t-1), v.chain(50000)):
            self.assertLessEqual((1-2*a+b)*v.FIX, upper)

    def test_reject_invalid_probabilities(self):
        for weights, points in [([0], [1]), ([-1], [0]), ([1], [2]), ([0.2], [1])]:
            with self.assertRaises(ValueError):
                v.check_law(dict(points=points, rows=[weights]*92, scale=1))

    def test_signed_ceiling(self):
        for n in range(-13, 14):
            for d in range(1, 8):
                self.assertLess((v.ceil(n, d)-1)*d, n)
                self.assertLessEqual(n, v.ceil(n, d)*d)


if __name__ == "__main__":
    unittest.main()
