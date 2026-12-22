# Local check of the small first moments

For odd signs $f,g$, write $p=(f+g)/2$, $q=(f-g)/2$ and $`t=\|m(p)\|`$ in the notation of the [angular proof](README.md#external-inputs-and-normalization). When $t\le0.584$ the local calculation gives

```math
B(f,g)<0.691272049647\quad\text{at }\alpha=0.999931.
```

At the reference value $\alpha=0.999937$ it gives $`B(f,g)\lt 0.691272088521`$, which checks the small-moment hypothesis of the earlier angular verifier. The other case uses the cap estimate from [Sebastian Pokutta's dyadic rotations](https://lemmata.iol.berlin/grothendieck-lower-bounds/dyadic-rotations). This check does not reproduce the exhaustive cap search.

The polygon inequality and [integer weights](polygon_weights.json) are from Pokutta's [proof archive](https://lemmata.iol.berlin/build/verification-ccae20dcde0e945f2a4fb9b71f13a0f0.zip), SHA-256 `fefcddee164a2cbc33b49fa2b649d53f0a2943a6caf0543445da9a1749c8b292`. The JSON transcribes `BASE` and `LAGS` from `polygons.py`. The new [checker](moments.py) computes maxima by subset sums, brackets cosine nodes by counting sign changes and uses integer error bounds on a dyadic grid. Its only other numerical inputs are the ten coefficients from [filters.py](filters.py).

## From polygons to harmonic inequalities

For each key with integer suffix $r$, take a regular $2r$-gon on a great circle. Read the signs $a_i$ of $f$ there and $b_i$ of $g$ on a copy shifted by $\delta\pi/(2r)$, with $\delta=1$ for `d` and zero otherwise. Each word satisfies $a_{i+r}=-a_i$ or $b_{i+r}=-b_i$, respectively. Let

```math
A_k=\frac1{2r}\sum_{i=0}^{r-1}(a_i a_{i+k}+b_i b_{i+k}),
 \qquad D_k=\frac1{2r}\sum_{i=0}^{r-1}(a_i b_{i+k}+b_i a_{i+k+\delta}).
```

In a weight list the first $\lfloor (r-1)/2\rfloor$ entries multiply $A_1,A_2,\ldots$, and the rest multiply $D_0,D_1,\ldots$. Divide all weights and the common offset by $10^8$.

For a single-word key `s`, each of the two autocorrelation sums is bounded by its single-word maximum. Complementing the word changes none of its autocorrelations. For the other keys a simultaneous cyclic shift preserves every score because the products are periodic with period $r$. Thus the first word need only run through the least binary representative of each orbit, including complements by shifting $r$ steps. For fixed $a$, reindex the two mixed terms to see that the coefficient of $b_i$ is a sum of weights times $a_{i-k}+a_{i+k+\delta}$. Starting with all $b_i=-1$, setting bit $i$ adds twice that coefficient. Repeated doubling of the list of sums covers all $2^r$ words. Add the precomputed autocorrelation of $b$ before maximizing. Summing the 13 maxima and the offset gives

```math
C_0=\frac{441748986381}{800800000000}.
```

Average each polygon over uniform rotations. Put $`u_l=\|p_l\|_2^2`$, $`v_l=\|q_l\|_2^2`$ for odd $l$. Their combined mass is one by Parseval. The expected same-word product at cosine $x$ has coefficients $u_l+v_l$ multiplying $P_l(x)$, while the mixed product has coefficients $u_l-v_l$. This is the [addition formula argument](README.md#a-polynomial-test-for-the-maximizer), using polarization for mixed products. Absolute convergence follows from the combined mass. To form $w_l^\pm$, replace $A_k$ by $P_l(\cos(k\pi/r))$ and $D_k$ by $\pm P_l(\cos((k+\delta/2)\pi/r))$, retaining the offset in both. Then

```math
\sum_l(w_l^+ u_l + w_l^- v_l)\le C_0 .
```

## Enclosing all odd degrees

Combine weights at equal angles. Zero angle contributes exactly one per unit of weight. For the other angles $j\pi/r$ in lowest terms, count sign changes in $U_0(x),\ldots,U_{r-1}(x)$, skipping zeros. Since $U_k(\cos\theta)=\sin((k+1)\theta)/\sin\theta$, the count equals the number of interior multiples of $\pi$ strictly between zero and $r\theta$. Thus it counts the roots strictly larger than $x$. Binary search encloses the $j$-th root from the right in $[a/D,(a+1)/D]$, $D=2^{90}$. The sign tests use the integer recurrence for $D^kU_k(a/D)$.

The Legendre recurrence uses $a/D$ rounded down to mesh $1/D$ at each step. Relative to applying the recurrence at $a/D$ to the true preceding values, one rounding and the cosine uncertainty introduce at most three units since $|P_l|\le1$ and $`(2l-1)/l\lt 2`$. The [energy argument](../dense/README.md#controlling-degrees-above-7999) then gives at most $e_l=3l(l+1)/2$ units of accumulated error. Use this to subtract the full possible error after multiplication by each signed weight.

The last degree is $N=4095$. If $p',r'$ are the two final integer values, put $s=|Dp'-ar'|+D(e_{N-1}+e_N+1)$. It bounds $D^2|P_{N-1}(x)-xP_N(x)|$ by the same cosine enclosure. For all $l\ge N$, the energy inequality gives

```math
D^2|P_l(x)|^2 \le (|r'|+e_N)^2+\frac{s^2}{D^2-(a+1)^2}.
```

The checker verifies that for both signs the contribution at zero angle dominates the absolute contributions beyond the cutoff. It checks the intervening odd degrees individually. Both weights are nonnegative from degree 23 onward.

## Closing the bound

Write $d_1=1$, $d_l=\alpha c_l$ through degree 21 and zero thereafter. Let $\epsilon$ be the maximum of zero and the enclosed upper values of $d_l-w_l^+$ and $-d_l-w_l^-$ for $3\le l\le21$. At degree one the lower estimates satisfy $w_1^-\ge-1$ and $1-\underline w_1^+-\epsilon\ge0$, where the underline denotes the computed lower endpoint. Since $u_1=t^2$,

```math
B(f,g)=\sum_l d_l(u_l-v_l)
 \le C_0+\epsilon+(1-\underline w_1^+-\epsilon)\,0.584^2.
```

[Moments.lean](../N11/Upper/Moments.lean) checks the splitting identities, the averaging implication, and this comparison for summable harmonic data. The harmonic representation, finite enumeration and rational enclosures are external to Lean.

## Replay

From `N11/upper`, run

```sh
python3 -B -m unittest test_moments test_upper
python3 -B moments.py
python3 -B verify.py
```

The first verifier establishes the small-moment estimate used in the second. The rotation cap is the remaining external numerical input. The [local checks](moments.txt) include the Lean reports.
