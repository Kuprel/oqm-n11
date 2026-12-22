# How much can the same sign pairs gain?

For the 177 distinct pairs of sign functions in the [sector model](README.md#the-model) before adding the extra strip, the best coefficient margin is **strictly below $0.69198213$**. This includes arbitrary mixtures of the pairs, a separate continuous choice of latitude distribution for each pair, and additional isotropic averaging. The [sector-only lower bound](README.md#results-and-independent-checks) of $0.691978388747396157714813$ leaves less than $0.000003741252603842285187$ available by those changes. This is less than 1% of the interval between the lower bound and the [conditional upper bound](../upper/README.md).

The limit applies only to the coefficient margin of this family. It gives **no upper bound on N11**. New pairs, relative rotations that change their projection products, and different ways of proving locality remain possible.

## A finite test of every mixture

Use the odd degrees and the projection products $c_{in}$ of the [locality calculation](../response/README.md#the-polynomial-and-the-locality-test). Let $\mu_i$ be nonnegative measures on $[-1,1]$ with combined mass one. Write

```math
a_n=\sum_i \int c_{in}P_n(t)\,d\mu_i(t),
 \qquad L(a)=a_1-\sum_{n>1}|a_n|.
```

These sums converge absolutely since the products for each pair satisfy $\sum_n|c_{in}|\le1$. Swapping the two signs preserves the products. Flipping one sign is equivalent to negating $t$ because the degrees are odd.

An extra isotropic average can be absorbed into the measures. With a fixed pole, choose a point uniformly at latitude cosine $t$ and apply an independent isotropic transition. Conditional on the cosine $s$ between the old and new point, the new point is uniform on the corresponding circle about the old point. Its cosine $t'$ with the pole satisfies $\mathbb E[P_n(t')\mid s,t]=P_n(s)P_n(t)$ by the spherical addition formula. Averaging over $s$ gives the transition multiplier times $P_n(t)$. Taking the law of $t'$ realizes all degrees simultaneously. This includes the central rotation filter used in the construction.

Read [functional.json](functional.json) as 512 integers divided by $10^{12}$ in order $n=1,3,\ldots,1023$. Extend by zero afterward. These numbers satisfy $d_1=1$ and $|d_n|\le1$. Consequently

```math
L(a)\le\sum_n d_n a_n
 =\sum_i\int S_i(t)\,d\mu_i(t)
 \le\max_{i,\,0\le t\le1}|S_i(t)|,\qquad
 S_i(t)=\sum_n d_n c_{in}P_n(t).
```

The last step uses oddness and the total mass. If all higher coefficients vanish, $L(a)$ is the visibility of the resulting exact linear correlation. A numerical linear program found the functional by adding trial latitudes with large scores. Only the rounded integers and the following continuous bound enter the proof.

### A response outside this family

Take the [equatorial strip](README.md#adding-an-equatorial-strip) with height $9/2048$, the same response on both sides, and $t=1$. Plugging its product intervals into the same functional gives

```math
S_{\rm strip}(1)\ \ge\
 \frac{1558697031008997122161989404}{2^{51}\,10^{12}}
 > 0.69220053.
```

The numerator sums the smaller product of each signed integer weight with the two corresponding interval endpoints. The [test suite](../test_dense.py) checks the strict inequality. This separates the strip from the original family even after taking convex combinations and isotropic averages. Its score is an upper estimate on its coefficient margin. Only the full mixture calculation supplies a new visibility lower bound. The limit of $0.69198213$ does not apply to the enlarged family.

## Bounding the score between endpoints

Write $\hat c_{in}$ and $\rho_{in}$ for the midpoint and radius of the [projection interval](coefficients.txt) after division by $2^{51}$. Replacing $c$ by $\hat c$ changes $S_i$ by at most $R_i=\sum_n|d_n|\rho_{in}$ uniformly. Denote the midpoint polynomial at $t=\cos\theta$ by $T_i(\theta)$.

The Fourier coefficients of $P_n(\cos\theta)$ are nonnegative and sum to one. Indeed its generating function factors as

```math
(1-2z\cos\theta+z^2)^{-1/2}
 =(1-ze^{\mathrm i\theta})^{-1/2}(1-ze^{-\mathrm i\theta})^{-1/2}.
```

In the coefficient of $z^n$, the weight of frequency $2k-n$ is $4^{-n}\binom{2k}{k}\binom{2n-2k}{n-k}$. The absolute second derivative is therefore bounded by the negative second derivative at $\theta=0$. By the chain rule and the Legendre equation at one this equals $P'_n(1)=n(n+1)/2$. It follows that

```math
\sup_\theta |T_i''(\theta)|\le K_i
 =\sum_n |d_n\hat c_{in}|\,n(n+1)/2.
```

Subdivide $x\in[0,1]$ dyadically with $t=1-x^2$. Since $\theta=2\arcsin(x/\sqrt2)$ has derivative $2/\sqrt{2-x^2}\le2$, an interval of width $w$ in $x$ spans at most $2w$ in angle. Linear interpolation **in angle** incurs error at most $K_i(2w)^2/8=K_iw^2/2$ by the two-point interpolation remainder.

At a dyadic endpoint the argument $1-x^2$ is rational. The integer recurrence rounds down on a mesh of $10^{-25}$, with absolute error bounded by $n(n+1)/2$ mesh units by the [energy argument](README.md#controlling-degrees-above-7999). Hence the computed endpoint values $\widetilde T_i$ differ from $T_i$ by at most $K_i/10^{25}$. For each pair the acceptance test is

```math
\max\left(|\widetilde T_i(\theta_L)|,|\widetilde T_i(\theta_R)|\right)
 +R_i+K_i/10^{25}+K_iw^2/2 < 0.69198213.
```

[fixed_shapes.py](../fixed_shapes.py) checks this inequality by integer arithmetic. Subdivision starts at the full interval and each split covers both children. A failed endpoint or exhausted depth causes rejection. All pairs passed on a common partition of 284 intervals with maximum depth 16. Finiteness makes the upper bound strict even after maximizing over every latitude and pair.

## Replay

From `oqm-n11`, run

```sh
python3 -B fixed_shapes.py
```

[Functional.lean](../N11/Dense/Functional.lean) checks the analytic interpolation inequality for either sign of the score and the probability mixture argument under a pointwise bound. Apply the latter with the leading degree as $f$, the 511 higher degrees in the functional as $g$, and the total absolute residual as $R$. The input intervals, curvature bound and subdivision are outside Lean.

The Python check uses the same projection table as the lower bound. The [full replay](README.md#replay) rebuilds it from the sign heights. The [verification record](verification.txt) includes both runs. The comparison to the conditional upper bound appears only in the last arithmetic check of the remaining room.
