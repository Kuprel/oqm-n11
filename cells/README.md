# A lower bound from free sign patterns

```math
\boxed{v_{\rm proj}\ge 0.691983842665865390048915},\qquad K_G(3)\lt 1.445120447 .
```

This raises the [previous bound](../wide/README.md) $0.691981357365$ by $0.000002485$. The [paper](../paper.md) has the whole proof. This page describes the data and how to check it.

## What is new

Earlier certificates used sign functions that reverse once in each longitude sector, and later added functions that oscillate with latitude. The [limit on those functions](../wide/LIMIT.md) is below $0.69198245$ for any weights and latitudes. Here every cell of a grid with 512 northern height bands and 2,048 sectors may have its own sign. The new bound passes that limit, which is possible only with new pairs.

The certificate is also simpler. It has 461 pairs and 12 latitudes shared by all pairs. It uses no band signs, no oscillating group and no correction from three signs.

## Files

| File | Content |
|---|---|
| `patterns.txt.xz` | Number of pairs, then one line per function in the order $f_1,g_1,f_2,\dots$. Each of the 2,048 sectors is written as the sign just above the equator, the number of reversals, and their heights in units of $1/512$. |
| `coefficients.txt.xz` | One line per odd degree $n\le2047$: $n$, then for each pair a lower and an upper bound on $c_n(f,g)$ and a lower bound on $e_n$, in units of $2^{-51}$. |
| `law.json` | Latitude cosines in units of `1/scale`, their weights `profile`, and the pair weights `weights`. |
| `pins.json` | SHA-256 of the files above, the endpoint in units of $10^{-24}$ and the bound on $10^9K_G(3)$. |
| `cells.cpp` | Computes `coefficients.txt` from `patterns.txt` and the table of polar integrals. |
| `rebuild.py` | Builds that table and repeats every projection. |

## Replay

From the repository root with Python 3.9 or later:

```sh
python3 -B -m unittest test_cells
python3 -B verify_cells.py
python3 -B cross_cells.py
```

To recompute every projection from the patterns, with a C++17 compiler, GMP and 4.4 GB of temporary space:

```sh
python3 -B cells/rebuild.py
```

The optional argument is the number of parallel jobs, 4 by default. See the [verification record](verification.txt).

## Result

| Quantity, in units of $10^{-24}$ | Bound |
|---|---:|
| First coefficient | at least 691984116372765256466749 |
| Absolute sum of degrees 3 to 2,047 | at most 214100648803761501 |
| Absolute sum of degrees 2,049 to 7,999 | at most 59606251062656333 |
| **Margin** | **at least 691983842665865390048915** |

## How the patterns were found

The search is not part of the proof. For a mixture of pairs, linear programming duality gives numbers $\lambda_n$ with $\lambda_1=1$ and $|\lambda_n|\le1$. A pair improves the mixture if its score $\sum_n\lambda_nc_n(f,g)$ exceeds the current value. For fixed $g$ the best $f$ is the sign of an explicit function on the cells, and the other way round. Alternating the two steps climbs to a local maximum, and the resulting pairs join the linear program.

The search began near the $\lambda$ that is best at degrees up to 43, because the scores of the older pairs are far from optimal there. It stopped at $0.69198400$, with new pairs scoring at most about $0.6919846$ against functionals near the last one. At this resolution little more should be expected. The smoothing needed to control degrees above 2,047 alone costs about $0.0000015$. The [numerical ceiling](../upper/CEILING.md) for all patterns is about $0.691987$.

## Lean scope

[Cells/Signs](../N11/Cells/Signs.lean) proves that every cell pattern is measurable, bounded by one and odd. [Cells/Identity](../N11/Cells/Identity.lean) proves the bound, and one local model for all directions, from the three numerical bounds in the table. It holds for any mixture of cell patterns. The certificate is the case `H = 512` and `N = 1024`, half the number of sectors, with one index for each pair and latitude. Its weight is the product of the two normalized weights in `law.json`. The patterns are not in Lean. Those bounds and the projection program are checked outside Lean.
