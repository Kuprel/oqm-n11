"""Check the truncation constants in response/WINDOW.md with exact fractions.

This computes no optimum. The estimate applies to the full response hull.
"""
from fractions import Fraction
from verify import require, rotation
from verify_response import character_weights


def loss(b):
    """Use the discrete Dirichlet energy of the character coefficients."""
    require(len(b) > 1 and any(b) and all(type(x) is int and x >= 0 for x in b),
            "nonnegative nonzero integer sequence required")
    energy = 2*b[0]**2+b[-1]**2+sum((x-y)**2 for x, y in zip(b, b[1:]))
    denominator = 3*sum(x*x for x in b)
    return Fraction(energy, denominator)


def check():
    b = character_weights()
    delta = loss(b)
    numerator, denominator = rotation(b)[0]
    require(1-delta == Fraction(numerator, denominator), "degree-one identity")
    require(delta == Fraction(9462747275062521766327, 46018756557387806330339939127),
            "truncation constant")
    require(0 < delta < Fraction(206, 10**9), "unconditional error check")
    print("Degree-one multiplier", 1-delta)
    print("Unconditional upper bound on the full response optimum's error", delta)
    # This optional comparison uses the independent upper bound, not the local search.
    external = Fraction(692355903, 10**9)
    require(external*delta < Fraction(142368, 10**12), "conditional error check")
    print("If v_proj is below 0.692355903, the error is below 0.000000142368.")
    return delta


if __name__ == "__main__":
    check()
