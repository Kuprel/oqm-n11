"""Generate the exact two-coordinate law at d=2 in Q(sqrt(10)).

Use z=sqrt(3/5) with all six longitudes and z=0 with the first three.
These are representatives of nine antipodal pairs. Weights are 5/54 on
the upper ring and 8/54 on the equator.
"""
from collections import Counter
from itertools import product


def entry(i, j):
    """Integer coordinates of 2916 times both weighted Legendre kernels."""
    c = (2, 1, -1, -2, -1, 1)[(i-j) % 6]  # twice the azimuth cosine
    w = (5 if i < 6 else 8)*(5 if j < 6 else 8)
    # The dot product is (a+b sqrt(10))/10 and a*b = 0.
    if i < 6 and j < 6:
        a, b = 6+2*c, 0
    elif i >= 6 and j >= 6:
        a, b = 5*c, 0
    else:
        a, b = 0, c
    t = 5*(a*a+10*b*b)-300
    nums = (600*w*a, 600*w*b, 7*w*a*t, 7*w*b*t)
    if any(x % 2000 for x in nums):
        raise ArithmeticError("unexpected denominator")
    return tuple(x//2000 for x in nums)


def distribution():
    table = [[entry(i, j) for j in range(9)] for i in range(9)]
    counts = Counter()
    # Only even total moments are used. A global flip on either side
    # negates both coordinates, so we may pin one sign in each list.
    for bits in product((-1, 1), repeat=8):
        signs = bits+(1,)
        columns = [tuple(sum(signs[i]*table[i][j][k] for i in range(9))
                         for k in range(4)) for j in range(9)]
        total = tuple(sum(t[k] for t in columns) for k in range(4))
        values = [total]
        for col in columns[:8]:
            values += [tuple(x-2*y for x, y in zip(v, col)) for v in values]
        counts.update(values)
    if sum(counts.values()) != 2**16 or any(
            counts[a, -b, c, -d] != weight for (a, b, c, d), weight in counts.items()):
        raise ArithmeticError("multiplicity or field symmetry failed")
    return counts


def text():
    counts = distribution()
    lines = ["2916 %d %d" % (len(counts), sum(counts.values()))]
    lines.extend(" ".join(map(str, point+(w,))) for point, w in sorted(counts.items()))
    return "\n".join(lines)+"\n"


if __name__ == "__main__":
    print(text(), end="")
