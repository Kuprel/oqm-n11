# How much uncertainty comes from the degree cutoff?

Keep the character filter fixed, but allow all pairs of measurable signs on the sphere. Let $V_b$ be the best coefficient margin with that filter, defined below. For the [particular 4,001 weights](README.md#the-polynomial-and-the-locality-test) used in the certificate,

```math
0\le v_{\rm proj}-V_b
 \le \frac{9462747275062521766327}{46018756557387806330339939127}
 < 0.000000206 .
```

**This is a bound on the error of the full optimization.** The 154-pair calculation gives a lower bound on $V_b$. Its distance from $V_b$ is unknown. Adding the number above to the computed lower bound would give no valid upper bound on $v_{\rm proj}$.

The argument uses the harmonic method of [Team Marseille](https://hexagonmath.org/2612.01243v1) and the same finite-to-continuous comparison as in [Pokutta's kernel bounds](https://lemmata.iol.berlin/grothendieck-lower-bounds/). This note is a mathematical argument. The accompanying [integer calculation](../window.py) verifies the filter constants.

## A finite-dimensional objective

Take normalized surface measure $\sigma$ on $S^2$, a nonzero nonnegative vector $b_0,\dots,b_d$ with $d\ge1$, and the odd degrees $`J=\{1,3,\ldots,2d-1\}`$. Use the multipliers

```math
F_n=\frac{\sum_{|k-l|\le n\le k+l} b_k b_l}{(2n+1)\sum_k b_k^2}.
```

For measurable signs define $c_n(f,g)$ by

```math
(2n+1)\int_{S^2}\int_{S^2} f(x)g(y)P_n(x\cdot y)\,d\sigma(y)\,d\sigma(x).
```

These are the inner products of the degree-$`n`$ projections. Denote the closed convex hull of the vectors $c(f,g)$ by $H\subset[-1,1]^d$. Define

```math
V_b=\max_{c\in H}\left(F_1c_1-\sum_{n\in J,\ n>1}F_n|c_n|\right).
```

The maximum exists by compactness. A bounded response in $[-1,1]$ can be realized by thresholding against auxiliary uniform randomness, so latitude averaging is included in the hull. Odd degrees see only the odd parts of the functions. Those parts are bounded by one. Thus the central rotation filter and the common Haar average give a local odd polynomial with coefficients $F_n c_n$ for each sign pair. Mixtures and limits preserve locality of every finite table because the finite sign polytope is closed and convex. The [tangent argument](README.md#a-finite-proof-of-the-harmonic-score-bound) gives $V_b\le v_{\rm proj}$.

## Why the converse loses only the first multiplier

Write $v=v_{\rm proj}$. For any $`\varepsilon\gt 0`$, partition $S^2$ into finitely many measurable cells with representatives $x_i$ at Euclidean distance at most $\varepsilon$ from every point of their cell. The endpoint is local, so a finite mixture of sign lists realizes all $v x_i\cdot x_j$. Extend the lists by constants on the cells. The averaged product $K_\varepsilon(x,y)$ satisfies

```math
|K_\varepsilon(x,y)-v x\cdot y|\le 2v\varepsilon.
```

This construction uses only one finite experiment for each partition. No jointly measurable hidden-variable model on all directions is assumed. Each of the $d$ coefficient functionals is continuous under uniform convergence. The limiting vector is $(v,0,\ldots,0)$ by orthogonality of the Legendre polynomials with respect to $dt/2$ on $[-1,1]$. It belongs to $H$, so

```math
F_1v\le V_b\le v,\qquad V_b\le v\le V_b/F_1.
```

Here $`F_1\gt 0`$ for the specified filter. For a general filter with $F_1=0$ only the inequalities without division apply.

Degree one admits all adjacent character indices and all equal positive indices. Direct subtraction gives

```math
1-F_1=\frac{2b_0^2+b_d^2+\sum_{k=0}^{d-1}(b_{k+1}-b_k)^2}{3\sum_{k=0}^d b_k^2}.
```

The fraction at the top follows because $v\le1$. Using the independent reported bound $`v\lt 0.692355903`$ would reduce this cutoff estimate to $0.000000142368$. Neither estimate requires that the particular response search found an optimum.

## The missing upper certificate

Bilinear minimax on the compact convex hull and the coefficient box gives

```math
V_b=\min_{\lambda_1=1,\ |\lambda_n|\le1}\ \sup_{f,g}
      \sum_{n\in J}\lambda_n F_n c_n(f,g).
```

Indeed, minimizing at fixed $c$ gives its coefficient margin, and maximizing a linear functional on $H$ gives the supremum over the generating pairs. For a fixed $\lambda$, the inner problem can be restricted to signs of odd polynomials of degree at most $2d-1$. Fix $g$ and take $f$ to be the sign of

```math
x\longmapsto \sum_{n\in J}(2n+1)\lambda_n F_n
                    \int P_n(x\cdot y)g(y)\,d\sigma(y).
```

Then do the same for $g$ with this $f$ fixed. Each replacement can only increase the score. A zero polynomial allows any response, and values at zeros of a nonzero polynomial may be chosen arbitrarily. This proves equality of the two suprema without any assumption that alternating updates converge to a global maximizer.

Consequently an upper bound $U$ for **all** such pairs at a single admissible $\lambda$ gives $v\le U/F_1$. The finite search over height profiles does not give this global inequality. Bounding only the sampled profiles would reverse the needed direction.

For a sequence of cutoffs choose $b_k=\sin((2k+1)\pi/(2d+3))$. The identities $b_{-1}=-b_0$ and $b_{d+1}=0$ give $1-F_1=\tfrac43\sin^2(\pi/(2d+3))$ by the sine addition formula. Thus these finite-dimensional optima converge to $v$ with error $O(d^{-2})$. Their exact evaluation remains open.
