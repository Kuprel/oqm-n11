"""Cross-check the response law with direct character sums and a binary mesh.

Shares the inputs, the projection intervals, and the candidate disagreement
angles. No convolution, decimal Legendre grid, or main verifier tail routine.
Run from N11 with python3 -B cross_response.py.
"""
from itertools import accumulate
import verify
import verify_response as cert

GRID = 1 << 144
UNIT = 10**24
SCALE = 1 << 51
ODD = range(1, 8000, 2)


def up(a, b):
    return (a+b-1)//b


def direct(b):
    """Sum the admissible interval of the second character index."""
    sums = list(accumulate(b, initial=0))
    mass = sum(x*x for x in b)
    end = len(b)
    for n in ODD:
        value = 0
        for i in range(max(0, n-end+1), end):
            value += b[i]*(sums[min(i+n+1, end)]-sums[abs(i-n)])
        yield value, (2*n+1)*mass


def polynomial(t, base):
    """Round to nearest with ties toward positive infinity."""
    older, last = GRID, (2*GRID*t+base)//(2*base)
    yield last
    for n in range(2, 8000):
        z = (2*n-1)*t*last-(n-1)*base*older
        older, last = last, (2*z+n*base)//(2*n*base)
        if n % 2:
            yield last


def cross():
    law, rows = cert.inputs()
    b = cert.character_weights()
    filt = list(direct(b))
    verify.require(filt == verify.rotation(b), "character filters disagree")
    polys = [list(polynomial(t, law["scale"])) for t in law["points"]]
    err = [n*(n+1)//2 for n in ODD]
    signs = []
    q = 10**12
    for delta in verify.ANGLES:
        t = q-delta
        signs.append([GRID-2*x+y+3*e for x, y, e in zip(
            polynomial(t, q), polynomial(2*t*t-q*q, q*q), err)])
    mass = sum(map(sum, law["rows"]))
    den = mass*GRID*SCALE
    k = len(rows)
    center, widths = [0]*k, [0]*k
    raw, tail = 0, 0
    for i, weights in enumerate(law["rows"]):
        active = [(w, p) for w, p in zip(weights, polys) if w]
        h = sum(weights)
        values = [sum(w*p[j] for w, p in active) for j in range(len(ODD))]
        for j in range(k):
            a, b, _ = rows[j][i]
            # Twice the product of the midpoints plus a symmetric error.
            center[j] += (a+b)*values[j]
            widths[j] += (b-a)*abs(values[j])+2*max(abs(a), abs(b))*h*err[j]
        energy = [layer[i][2] for layer in rows]
        missing = SCALE - sum(energy)
        verify.require(missing >= 0, "negative spectral remainder")
        cost = [0]*k + [up((abs(values[j])+h*err[j])*filt[j][0], filt[j][1])
                        for j in range(k, len(ODD))]
        peak = max(cost)
        raw += missing*peak
        best = missing*peak*1000*GRID
        charged = [1000*GRID*x for x in cost]
        for s in signs:
            known = sum(a*b for a, b in zip(energy, s))
            for w in (240*peak, 247*peak):
                cap = max(4*w*GRID, max(a+w*b for a, b in zip(charged, s)))
                best = min(best, missing*cap+w*known)
        verify.require(best >= 0, "negative corrected cost")
        tail += best
    first = UNIT*(center[0]-widths[0])*filt[0][0]//(2*den*filt[0][1])
    residual = sum(up(UNIT*(abs(center[j])+widths[j])*filt[j][0], 2*den*filt[j][1])
                   for j in range(1, k))
    end = first-residual-up(UNIT*tail, den*1000*GRID)
    print("Direct character sums agree on all", len(filt), "odd degrees.")
    print("Independent lower numerator before correction", first-residual-up(UNIT*raw, den))
    print("Independent lower numerator after correction", end)
    verify.require(end >= cert.MARGIN, "symmetric enclosure too wide for claimed margin")
    return end


if __name__ == "__main__":
    cross()
