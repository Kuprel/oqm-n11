"""Independent accounting of the dense certificate on a binary mesh.

The height data, projection intervals, rational law, angles and prices are
shared. This check computes consecutive degrees and the energy of the
last pair directly, without the odd-degree reconstruction in verify_dense.
"""

from math import isqrt

from cross_response import GRID, UNIT, SCALE, ODD, direct, up, polynomial
import verify
import verify_dense as cert


def consecutive(a, b):
    values = [GRID, (2 * GRID * a + b) // (2 * b)]
    for n in range(2, 8000):
        x = (2 * n - 1) * a * values[-1] - (n - 1) * b * values[-2]
        values.append((2 * x + n * b) // (2 * n * b))
    n = len(values) - 1
    e = n * (n + 1) // 2
    y = abs(values[-1]) + e
    z = abs(b * values[-2] - a * values[-1]) + b * (e - n) + a * e
    bound = min(GRID, 1 + isqrt(y * y + up(z * z, b * b - a * a)))
    return values[1::2], bound


def chain(t):
    q = 10**12
    x = q - t
    p, a = consecutive(x, q)
    r, b = consecutive(2 * x * x - q * q, q * q)
    values = [GRID - 2 * j + k + 3 * n * (n + 1) // 2 for j, k, n in zip(p, r, ODD)]
    return values + [GRID + 2 * a + b]


def cross(inputs=cert.inputs, unadjusted=cert.UNADJUSTED, margin=cert.MARGIN):
    law, rows, prices = inputs()
    filt = list(direct(cert.character_weights()))
    verify.require(filt == verify.rotation(cert.character_weights()), "filter mismatch")
    polys = [list(polynomial(t, law["scale"])) for t in law["points"]]
    shifts = {t: chain(t) for t in {d for row in prices for d, _ in row}}
    den = sum(map(sum, law["rows"])) * GRID * SCALE
    k = len(rows)
    center = [0] * k
    widths = [0] * k
    first_tail = tail = 0
    mult = 10**6 * GRID
    err = [n * (n + 1) // 2 for n in ODD]
    for i, weights in enumerate(law["rows"]):
        active = [(w, p) for w, p in zip(weights, polys) if w]
        h = sum(weights)
        values = [sum(w * p[j] for w, p in active) for j in range(len(ODD))]
        for j in range(k):
            a, b, _ = rows[j][i]
            center[j] += (a + b) * values[j]
            widths[j] += (b - a) * abs(values[j]) + 2 * max(abs(a), abs(b)) * h * err[j]
        energy = [layer[i][2] for layer in rows]
        missing = SCALE - sum(energy)
        verify.require(missing >= 0, "negative remaining energy")
        cost = (
            [0] * k
            + [
                up((abs(values[j]) + h * err[j]) * filt[j][0], filt[j][1])
                for j in range(k, len(ODD))
            ]
            + [0]
        )
        peak = max(cost)
        first_tail += missing * peak
        correction = [0] * len(cost)
        for d, w in prices[i]:
            for j, x in enumerate(shifts[d]):
                correction[j] += peak * w * x
        cap = max(v * mult + y for v, y in zip(cost, correction))
        subtotal = missing * cap + sum(a * b for a, b in zip(energy, correction))
        verify.require(subtotal >= 0, "negative allowance")
        tail += min(subtotal, missing * peak * mult)
    first = UNIT * (center[0] - widths[0]) * filt[0][0] // (2 * den * filt[0][1])
    residual = sum(
        up(UNIT * (abs(center[j]) + widths[j]) * filt[j][0], 2 * den * filt[j][1])
        for j in range(1, k)
    )
    end = first - residual - up(UNIT * tail, den * mult)
    print("Direct character sums agree for all", len(filt), "odd degrees.")
    print(
        "Independent lower numerator before correction",
        first - residual - up(UNIT * first_tail, den),
    )
    print("Independent lower numerator after correction", end)
    verify.require(
        first - residual - up(UNIT * first_tail, den) == unadjusted,
        "unadjusted margin mismatch",
    )
    verify.require(end == margin, "binary margin mismatch")
    return end


if __name__ == "__main__":
    cross()
