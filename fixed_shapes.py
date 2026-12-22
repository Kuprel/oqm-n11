"""Bound the best visibility margin of the fixed 177 sign pairs.

The scope is the convex hull of the saved pairs with arbitrary latitude
laws and additional isotropic filtering. This cannot upper-bound N11.
See dense/LIMIT.md for the interpolation argument.
"""

import json

import verify
import verify_dense as dense

MESH = 10**25
DEN = 10**12
LIMIT = 69198213  # divided by 10^8
SCORE_DEN = 2 * DEN * verify.PROFILE_UNIT * MESH


def polynomial(a, b):
    """Odd P_n(a/b), rounded down with error n(n+1)/2 in mesh units."""
    p, q = MESH, a * MESH // b
    out = [q]
    for n in range(2, 1024):
        p, q = q, ((2 * n - 1) * a * q - (n - 1) * b * p) // (n * b)
        if n % 2:
            out.append(q)
    return out


def model(rows, dual):
    if (
        len(dual) != 512
        or dual[0] != DEN
        or any(type(x) is not int or abs(x) > DEN for x in dual)
    ):
        raise ValueError("invalid functional")
    if len(rows) != 512 or any(len(row) != dense.COUNT for row in rows):
        raise ValueError("incomplete projection table")
    degrees = range(1, 1024, 2)
    curvature = [n * (n + 1) // 2 for n in degrees]
    out = []
    for col in zip(*rows):
        coeff = [d * (l + h) for d, (l, h, _) in zip(dual, col)]
        interval = sum(abs(d) * (h - l) for d, (l, h, _) in zip(dual, col))
        k = sum(abs(v) * m for v, m in zip(coeff, curvature))
        # Uniform absolute vertical error and angular second derivative.
        out.append((coeff, interval * MESH + k, k * MESH))
    return out


def certify(rows, dual):
    polys = model(rows, dual)
    limit = SCORE_DEN * LIMIT // 10**8

    def endpoint(j, den):
        p = polynomial(den * den - j * j, den * den)
        values = [abs(sum(a * b for a, b in zip(c, p))) + err for c, err, _ in polys]
        if max(values) >= limit:
            raise ArithmeticError("endpoint outside target")
        return values

    def visit(j, depth, left, right):
        # x in [j/2^depth,(j+1)/2^depth] and cos(theta) = 1-x^2.
        scale = 2 << (2 * depth)
        if all(
            (limit - max(x, y)) * scale > k
            for x, y, (_, _, k) in zip(left, right, polys)
        ):
            return 1, depth
        if depth >= 28:
            raise ArithmeticError("subdivision limit reached")
        middle = endpoint(2 * j + 1, 2 << depth)
        n, a = visit(2 * j, depth + 1, left, middle)
        m, b = visit(2 * j + 1, depth + 1, middle, right)
        return n + m, max(a, b)

    return visit(0, 0, endpoint(0, 1), endpoint(1, 1))


def main():
    _, rows, _ = dense.inputs()
    dual = json.loads((dense.DATA / "functional.json").read_text())
    n, k = certify(rows, dual)
    print("Proved over", n, "intervals with maximum depth", k)
    print("Fixed-pair visibility margin <", LIMIT, "/ 100000000")
    upper_numerator = 69235534478 * 10**13
    room = LIMIT * 10**16 - dense.MARGIN
    verify.require(
        0 < 100 * room < upper_numerator - dense.MARGIN,
        "comparison with the conditional interval failed",
    )
    print("Remaining improvement for these pairs <", room, "/ 10^24")


if __name__ == "__main__":
    main()
