# How far the lower bound can still rise: numerical evidence

Nothing on this page is a proof. It reports a local search that may miss better sign patterns.

For odd $n\le L$ take numbers $\lambda_1=1$, $|\lambda_n|\le1$. If every pair of odd sign functions satisfies $\sum_n\lambda_nc_n(f,g)\le U$, then $v_{\rm proj}\le U$. This is the usual Bell functional argument with a zonal kernel. Let $U(L)$ be the smallest such $U$ when $L$ is fixed. The script [ceiling.py](ceiling.py) estimates $U(L)$ by alternating between a linear program for $\lambda$ and a search for the sign pair with the largest score. The signs are free on 512 height bands and 2,048 longitude sectors.

| $L$ | Best mixture found | Largest score found against the final $\lambda$ |
|---:|---:|---:|
| 5 | 0.6951189 | 0.6951189 |
| 9 | 0.6920260 | 0.6920260 |
| 13 | 0.6919872 | 0.6919870 |
| 17 | 0.6919872 | 0.6919872 |
| 21 | 0.6919866 | 0.6919867 |

If the search had found the true maximum each time, the last column would be a valid upper bound. The final scores come from 448 to 2,816 random starts per row, not used in building $\lambda$. Between 79% and 100% of them ended within $10^{-5}$ of the best score. That suggests, and does not prove, that the maxima are global.

So $v_{\rm proj}$ is probably below about $0.691987$. The [certified lower bound](../cells/README.md) is within about $0.000003$ of that value.

The best published upper bound is $0.692356$, from [Pokutta's dyadic rotations](https://lemmata.iol.berlin/grothendieck-lower-bounds/dyadic-rotations). For its functional the same search finds no score above $0.692104$. Its proof bounds a relaxed quantity instead, a mean over 16 rotations of a finite set of 142 rows. There a similar search finds $0.692269$. Most of the remaining interval therefore seems to come from the upper bound. A proof for a better functional such as the one printed by `ceiling.py 21` would close most of it. That needs a new exhaustive search and has not been attempted here.

Run `python3 upper/ceiling.py 21 90` with PyTorch, NumPy and SciPy. A GPU with 6 GB of free memory is enough.
