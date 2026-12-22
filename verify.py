"""Integer verification of a Werner projective visibility lower bound.

Only the four pinned data files in the external archive are read. All
coefficient generation, rotation filters, errors and final tests are local.
No optimizer or floating point operation is involved in accepting a bound.
"""
import argparse
import hashlib
import io
import json
import subprocess
from decimal import Decimal, localcontext
from fractions import Fraction
from pathlib import Path
from zipfile import ZipFile

ROOT = Path(__file__).resolve().parent
TABLE_HASH = "16dfcae2d3ca1e35510200b3dbdc2cdfd27129e89146a4f23a56b7c98d7f17dc"
ZIP = "a4ceb8d96c96c253c7b3a50cf4e604451a5624910d2ccd1751d2c7f530108974"
BASE = "KG3-Marseille/"
PROFILE = BASE + "packet/certificates/rounding/precedent/majoration3/"
N = 92
END = 8000
DEGREES = range(1, END, 2)
FIX = 10**32
UNIT = 10**24
PROFILE_UNIT = 2**51
ANGLES = (28000, 33000, 37000, 40000, 42000, 45000, 48000, 50000, 52000, 55000,
          60000, 66000, 73000, 79000, 90000, 105000, 130000, 160000, 195000, 240000, 300000)


def require(test, message):
    if not test:
        raise ValueError(message)


def inputs(path):
    blob = path.read_bytes()
    require(hashlib.sha256(blob).hexdigest() == ZIP, "unexpected source archive")
    with ZipFile(io.BytesIO(blob)) as z:
        model = json.loads(z.read(PROFILE + "model.json"))
        coeffs = json.loads(z.read(PROFILE + "v08/ordre3_maj/rotations.json"))["b"]
        reference = json.loads(z.read(PROFILE + "individual.json"))
        law = json.loads(z.read(BASE + "law.json"))
    require(model["pairs"] == [[i, 0, 1] for i in range(N)], "profile order")
    require(len(model["f"]) == len(model["g"]) == N, "wrong number of signs")
    heights = model["f"] + model["g"]
    require(all(len(h) == 512 and all(type(j) is int and abs(j) < 128 for j in h)
                for h in heights), "height data")
    return heights, coeffs, reference, law


def pack_heights(heights):
    return "".join(" ".join(map(str, h)) + "\n" for h in heights)


def table(text, reference, count=N):
    rows = []
    for line in text.splitlines():
        n, *values = map(int, line.split())
        require(n == 2*len(rows)+1 and len(values) == 3*count, "coefficient row")
        entries = list(zip(*[iter(values)]*3))
        require(all(l <= u and e >= 0 for l, u, e in entries), "profile interval")
        if reference is not None and n <= 439:
            old_degree, old = reference["data"][n//2]
            require(old_degree == n and len(old) == count, "reference order")
            for (l, u, _), (a, b, _) in zip(entries, old):
                require(l*reference["scale"] <= b*PROFILE_UNIT and
                        a*PROFILE_UNIT <= u*reference["scale"], "disjoint enclosures")
        rows.append(entries)
    require(len(rows) == 512, "expected every odd degree through 1023")
    return rows


def convolution(a, b):
    # Each convolution coefficient fits in one base 2^(8*width) digit.
    bound = min(len(a), len(b))*max(a)*max(b)
    width = (bound.bit_length()+7)//8
    def encode(v):
        return int.from_bytes(b"".join(k.to_bytes(width, "little") for k in v), "little")
    product = (encode(a)*encode(b)).to_bytes((len(a)+len(b)-1)*width, "little")
    return [int.from_bytes(product[j:j+width], "little")
            for j in range(0, len(product), width)]


def rotation(b):
    require(len(b) == 4001 and all(type(k) is int and k >= 0 for k in b) and any(b),
            "rotation data")
    corr = convolution(b, b[::-1])[len(b)-1:]
    diag = convolution(b, b)
    mass = sum(k*k for k in b)
    require(corr[0] == mass, "convolution")
    # Start with the full diagonal strip |i-j| <= n, then subtract i+j < n.
    band = mass
    excluded = 0
    out = []
    for n in range(1, END):
        if n < len(corr):
            band += 2*corr[n]
        excluded += diag[n-1]
        if n % 2:
            num, den = band-excluded, (2*n+1)*mass
            require(0 <= num <= den, "rotation coefficient")
            out.append((num, den))
    return out


def legendre(a, b):
    require(type(a) is int and type(b) is int and abs(a) <= b and b > 0, "cosine")
    u, v = FIX, a*FIX//b
    terms = [v]
    for n in range(2, END):
        u, v = v, ((2*n-1)*a*v-(n-1)*b*u)//(n*b)
        if n % 2:
            terms.append(v)
    return terms


def ceil(a, b):
    return -((-a)//b)


def check_law(law, count=N):
    points, weights, base = law["points"], law["rows"], law["scale"]
    require(len(weights) == count and len(points) > 0 and type(base) is int and base > 0,
            "law dimensions")
    require(all(type(t) is int and abs(t) <= base for t in points), "latitudes")
    require(all(len(row) == len(points) and all(type(x) is int and x >= 0 for x in row)
                for row in weights), "joint weights")
    total = sum(map(sum, weights))
    require(total > 0, "empty law")
    return points, weights, base, total


def combine(rows, filt, law, scale=PROFILE_UNIT):
    count = len(rows[0])
    require(count > 0 and all(len(row) == count for row in rows), "table dimensions")
    points, weights, base, total = check_law(law, count)
    polynomials = [legendre(t, base) for t in points]
    lo = [0]*len(rows)
    hi = [0]*len(rows)
    costs = []
    for i, row in enumerate(weights):
        mass = sum(row)
        active = [(a, p) for a, p in zip(row, polynomials) if a]
        tail = [0]*len(DEGREES)
        if mass:
            for j, n in enumerate(DEGREES):
                v = sum(a*p[j] for a, p in active)
                err = mass*(n*(n+1)//2)
                if j < len(rows):
                    l, h, _ = rows[j][i]
                    products = (l*(v-err), l*(v+err), h*(v-err), h*(v+err))
                    lo[j] += min(products)
                    hi[j] += max(products)
                else:
                    num, den = filt[j]
                    tail[j] = ceil((abs(v)+err)*num, den)
        costs.append(tail)
    # Each contribution is rounded independently in the adverse direction.
    den = FIX*total*scale
    linear = UNIT*lo[0]*filt[0][0]//(den*filt[0][1])
    residual = sum(ceil(UNIT*max(-lo[j], hi[j])*filt[j][0], den*filt[j][1])
                   for j in range(1, len(rows)))
    rem = [scale-sum(layer[i][2] for layer in rows) for i in range(count)]
    require(min(rem) >= 0, "negative remaining energy")
    tail = ceil(UNIT*sum(r*max(c) for r, c in zip(rem, costs)), den)
    return linear, residual, tail, costs, den


def chain(delta):
    # t = cos(theta), u = cos(2 theta); each is rational.
    q = 10**12
    t = q-delta
    a = legendre(t, q)
    b = legendre(2*t*t-q*q, q*q)
    # 2*(1-P_n(t)) - (1-P_n(u)), bounded from above in units of FIX.
    return [FIX-2*p+r+3*(n*(n+1)//2) for p, r, n in zip(a, b, DEGREES)]


def sharpen(rows, costs, den, angles, profile_scale=PROFILE_UNIT):
    # For a sign, endpoint disagreement implies a disagreement on one
    # of two adjacent arcs. A nonnegative multiple of the resulting
    # Legendre sum can therefore only raise a tail estimate.
    # For degrees beyond the rotation cutoff use 1-2P(t)+P(u) <= 4.
    shifts = [chain(delta) for delta in angles]
    result = 0
    scale = 1000*FIX
    for i, cost in enumerate(costs):
        peak = max(cost)
        if not peak:
            continue
        known = [layer[i][2] for layer in rows]
        remaining = profile_scale - sum(known)
        best = remaining*peak*scale
        for shift in shifts:
            adjustment = sum(e*g for e, g in zip(known, shift))
            for weight in [240, 247]:
                factor = weight*peak
                ceiling = max(4*FIX*factor, max(v*scale+factor*g for v, g in zip(cost, shift)))
                best = min(best, remaining*ceiling+factor*adjustment)
        require(best >= 0, "negative tail")
        result += best
    return ceil(UNIT*result, den*scale)


def baseline(reference, coeffs, original):
    scale = reference["scale"]
    rows = [v for _, v in reference["data"]]
    a, e, tail, costs, den = combine(rows, rotation(coeffs), original, scale)
    require(a-e-tail == 691938456143579654902482, "published law mismatch")
    better = sharpen(rows, costs, den, ANGLES, scale)
    require(a-e-better == 691938469505023554070198, "chain estimate mismatch")
    print("Original degree-439 margin", a-e-tail)
    print("Same inputs with disagreement bound", a-e-better)


def verify(archive, profiles, lawfile=None, compare=False):
    heights, coeffs, reference, original = inputs(archive)
    if compare:
        baseline(reference, coeffs, original)
    if profiles:
        output = subprocess.run([str(profiles.resolve())], check=True,
                                input=pack_heights(heights), text=True, stdout=subprocess.PIPE)
        text = output.stdout
    else:
        text = (ROOT/"coefficients.txt").read_text()
    require(hashlib.sha256(text.encode()).hexdigest() == TABLE_HASH, "table digest mismatch")
    rows = table(text, reference)
    print("All 20240 overlapping coefficient intervals agree.")
    filt = rotation(coeffs)
    if compare:
        a, e, tail, costs, den = combine(rows, filt, original)
        require(a-e-tail == 691940183548347490699042, "extension mismatch")
        print("Degree 1023 with original sampling", a-e-tail)
        better = sharpen(rows, costs, den, ANGLES)
        require(a-e-better == 691940214783833537574120, "original sampling mismatch")
        print("Same calculation with disagreements", a-e-better)
    law = json.loads((lawfile if lawfile else ROOT/"law.json").read_bytes())
    a, e, tail, costs, den = combine(rows, filt, law)
    print("Candidate law, before the sign inequality", a-e-tail)
    tail = sharpen(rows, costs, den, ANGLES)
    margin = a-e-tail
    require(margin > 0, "nonpositive bound")
    if lawfile is None:
        require(margin == 691955446332438414673519, "candidate lower endpoint failed")
        require(UNIT*10**9 < margin*1445179752, "upper endpoint failed")
    print("Units of 10^-24")
    print("L1 >=", a, "residual <=", e, "tail <=", tail)
    print("v_proj >=", str(margin)+"/"+str(UNIT))
    print("K_G(3) <=", Fraction(UNIT, margin))
    with localcontext() as ctx:
        ctx.prec = 32
        print("Reciprocal approximation", Decimal(UNIT)/Decimal(margin))
    return margin


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("archive", type=Path)
    parser.add_argument("--profiles", type=Path, help="rebuild with this profiles executable")
    parser.add_argument("--law", type=Path, help="alternative conditional law for exploration")
    parser.add_argument("--compare", action="store_true", help="replay reference law at both truncation degrees")
    args = parser.parse_args()
    verify(args.archive, args.profiles, args.law, args.compare)
