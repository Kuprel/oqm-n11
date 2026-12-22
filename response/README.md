# A sign response certificate for the noisy singlet

This is computer-assisted partial progress on [N11](https://openquantumproblems.com/p/N11). In the single-copy experiment with arbitrary finite projective measurements and no postselection, the calculation gives

```math
v_{\rm proj}\geq 0.691971423797253196237528,\qquad
K_G(3)<1.445146383.
```

The increase over the [earlier local certificate](../NOTE.md) is $0.000015977464814781564009$. The independent [upper bound on the visibility](https://lemmata.iol.berlin/grothendieck-lower-bounds/) follows from the reported $`K_G(3)\gt 1.44434386422`$. Taking that claim as given leaves a gap of less than $0.000384480$. We have not rerun that lower-bound search on $K_G(3)$. The exact projective threshold is still open. The projective result provides no new lower bound for arbitrary POVMs.

The [cutoff analysis](WINDOW.md) gives a precise optimization problem for a matching upper bound. It separates the effect of truncating the harmonics from the unknown loss due to the finite sign search.

## What changed

The construction starts from the sector profiles of [Team Marseille, §§10–11 and projection appendix](https://hexagonmath.org/2612.01243v1), licensed [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/), and the idea of [selecting latitudes conditionally on profiles](https://lemmata.iol.berlin/grothendieck-lower-bounds/profile-latitudes) from Sebastian Pokutta. The [earlier note](../NOTE.md) gives the sign convention, integral recurrence, rounding errors and source data.

The new [response data](signs.json) contain 154 distinct pairs. Three are unchanged from the original 92. In the remaining 151 at least one height list has changed. Each list specifies the first 512 of 1,024 equal longitude sectors. At sector $j$ the sign is positive above height $h_j/128$ and negative below it. Use $h_{j+512}=-h_j$. Boundaries have surface measure zero. The longitude centers are $2\pi j/1024$.

Each of the 120 latitude cosines is the integer in `points` divided by `scale`. Divide each entry of `rows` by the **actual total** $999999999999999944$. There are 2,928 positive entries. Each entry gives the joint probability of a pair and a latitude. No additional normalization by row is required.

The search alternated between the two sides of a pair. With one side fixed, a weighted harmonic score is linear in the other sign. The sector height can therefore be optimized separately for each longitude, subject to antipodal symmetry. We evaluated the candidate heights with Fourier synthesis and added selected responses to a linear program. The program maximized the first coefficient less the absolute residuals. Search passes used truncated scores, varying step limits and smoothed dual weights. The last pass priced the resulting pairs against different conditional latitude distributions. The final rounding and verification use only the saved data. The proof makes no assumption of search optimality.

## The polynomial and the locality test

Let $P_n$ be the Legendre polynomial with $P_n(1)=1$. For a sign pair $(f_i,g_i)$ let $c_{in}$ be the inner product of its degree-$`n`$ spherical projections in probability surface measure. Let $e_{in}$ be the average of their squared norms. Then $|c_{in}|\le e_{in}$, $\sum_n e_{in}=1$, and even degrees vanish.

Use the rotation law in the [first note](../NOTE.md#data-and-rotation-law) with a new integer sequence. For $0\le k\le4000$ set

```math
D=8003,\qquad s=2k+1,\qquad u=s(D-s),\qquad b_k=u(2D^2+3u).
```

The squared character sum gives a nonnegative probability density after division by $\sum b_k^2$. With $p_{ij}$ the joint law above, the coefficient of degree $`n`$ is

```math
a_n=F_n \sum_i c_{in}\sum_j p_{ij}P_n(t_j),\qquad
 F_n=\frac{\sum_{|k-l|\le n\le k+l} b_k b_l}{(2n+1)\sum_k b_k^2}.
```

To obtain this identity, average one response at the sampled latitude, then apply the independent central rotation, and average the pair over a common Haar rotation. Circle averaging on degree $`n`$ multiplies by $P_n(t_j)$. The character product rule gives $F_n$, and the spherical addition formula for the common rotation yields $c_{in}P_n(x\cdot y)$. All steps average bounded responses. Conditional means in $[-1,1]$ can be realized with local coins. The resulting polynomial defines a local table on any finite list of directions. Only odd degrees up to 7,999 can contribute.

For a finite Bell functional let $Q$ be its maximum over vector directions in three dimensions and $C$ its maximum over signs. At a vector maximizer the absolute score of every $P_n$, $`n\gt 0`$, is at most $Q$, as proved below. Hence

```math
\left(a_1-\sum_{n\ge3}|a_n|\right)Q\le C.
```

The coefficient margin is a visibility lower bound by separation of the finite sign polytope and the [projective reduction](https://arxiv.org/abs/quant-ph/0606138). The argument includes equality at the lower endpoint.

## A finite proof of the harmonic score bound

The bound itself is due to [Marseille Team Maths, §11.1](https://hexagonmath.org/2612.01243v1). The Lean proof constructs the Gram representation it needs, so this step does not require a rotation integral. Write $t=x\cdot y$. Start with the single constant feature for $P_0$. Given smooth features $f_i$ with $\sum_i f_i(x)f_i(y)=P_n(t)$, take all three coordinates of

```math
\frac{(n+1)x f_i(x)-\nabla_S f_i(x)}{\sqrt{(n+1)(2n+1)}}.
```

Here $\nabla_S$ denotes the projection of the gradient onto the tangent plane. Differentiate the old Gram identity along the sphere in each argument. The gradient contraction is

```math
\sum_i\nabla_S f_i(x)\cdot\nabla_S f_i(y)
=(t^3-t)P_n''(t)+(1+t^2)P_n'(t)
=n(n+1)tP_n(t)+(1-t^2)P_n'(t).
```

The two cross terms each use $(1-t^2)P_n'(t)$. The new Gram sum is thus $tP_n(t)+(t^2-1)P_n'(t)/(n+1)=P_{n+1}(t)$. [LegendreModes](../N11/LegendreModes.lean) checks the derivative rules, differential equation and three-term recurrence. [LegendreFrame](../N11/LegendreFrame.lean) proves the factorization for every degree.

For $`n\gt 0`$ take the angular derivatives $u_i(x)=x\times\nabla f_i(x)/\sqrt{n(n+1)}$. The mixed derivative identity gives

```math
\sum_i u_i(x)\cdot u_i(y)
=\frac{(t^2-1)P_n''(t)+2tP_n'(t)}{n(n+1)}
=P_n(t).
```

These vectors are tangent and their squared lengths sum to one at each point. For any field $u$ perturb $x$ by the exact unit vector

```math
x_s=\frac{(1-s^2|u|^2)x+2su}{1+s^2|u|^2}.
```

At a maximizer the sum of the score changes at $s$ and $-s$ is nonpositive. Divide by $4s^2$ and let $s$ tend to zero. For fields $u,v$ the tested table becomes $2u(x)\cdot v(y)-(|u(x)|^2+|v(y)|^2)t$. Sum this inequality with $u=u_i$ and $v=\pm u_i$. The two choices give both sides of the absolute bound. [TangentScore](../N11/TangentScore.lean) and [AngularFrame](../N11/AngularFrame.lean) check the argument for arbitrary finite real functionals.

## Integer accounting

The [projection intervals](coefficients.txt) are in units of $2^{-51}$. The [previous derivation](../NOTE.md#rebuilding-the-projections) applies unchanged to the new heights. The table has 512 rows and 154 triples per row. Degrees beyond 1,023 are bounded using the unused projection energy and the [three-sign disagreement inequality](../NOTE.md#a-constraint-on-where-tail-energy-can-lie). All entries below are integer multiples of $10^{-24}$.

| Quantity | Integer |
|---|---:|
| First coefficient, lower | 691972637382990905317207 |
| Absolute residual from 3 to 1,023, upper | 878860435377978644 |
| Tail before the disagreement correction, upper | 343764898280868989 |
| Tail after the correction, upper | 334725302331101035 |
| Visibility before the correction, lower | 691971414757657246469574 |
| Visibility after the correction, lower | 691971423797253196237528 |

Subtract the low-degree residual and **one** tail bound from the first coefficient. The reciprocal comparison is by integer cross multiplication.

## What was checked

The [reproduction commands](../README.md#reproduce-the-response-certificate) use the same data with two arithmetic implementations. The main verifier uses integer convolution, a $10^{-32}$ Legendre mesh and interval endpoint products. The second uses direct character sums, a $2^{-144}$ mesh with nearest rounding and symmetric product enclosures. Both agree on the 4,000 filter fractions and the two lower numerators above. The second check shares the sign data, projection table and disagreement angles. Rebuilding the projection intervals from the heights gave a byte-for-byte match.

[CheckWerner](../checks/CheckWerner.lean) audits the variational argument and the passage from a response identity to the physical threshold. [ResponseMargin](../N11/ResponseMargin.lean) takes the integral identity and coefficient bounds as hypotheses. The spherical averaging identity is now proved in [Response](../N11/Average/Response.lean). The projection integrals and the integer runs still need formal verification. Neither the numerical improvement nor the formal lemmas determine the exact value.
