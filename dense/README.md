# A finer local model for the two-qubit Werner state

**Projective visibility at least $0.691978388760545122496191$.** This is local, computer-assisted partial progress on [N11](https://openquantumproblems.com/p/N11). The new construction refines the [154-pair model](../response/README.md) and improves the lower bound by $0.000006964963291926258663$. The reciprocal comparison gives $`K_G(3)\lt 1.445131837`$. The corresponding upper bound on projective visibility is a [separate argument](../upper/README.md) with external inputs. The exact threshold and the threshold for general POVMs remain open.

The sector model alone gives $0.691978388747396157714813$. A [separate certificate](LIMIT.md) bounds the best coefficient margin of those 177 pairs by $0.69198213$ for arbitrary latitude mixtures. Changes to their weights and angles can close less than 1% of the remaining interval to the conditional upper bound. The final model adds [one more pair](#adding-an-equatorial-strip) outside that family.

## The model

[signs.json](signs.json) contains 178 mixture components with 177 distinct pairs of signs. Using zero-based indices, components 0 and 86 share a pair and have different conditional latitude distributions. Keeping their contributions separate permits different tail estimates. There are 102 latitude cosines and 4,026 positive weights. Divide the integers in `rows` by their actual sum $999999999999999914$ and the entries of `points` by the stored `scale`.

Divide longitude into $N=2048$ sectors centered at $2\pi j/N$. Each profile lists 1,024 integers in the range $(-512,512)$. The height in its sector is $h_j/512$. Complete it by $h_{j+1024}=-h_j$. The response is positive above the height and negative below it. Null boundaries can be assigned antipodally. The earlier grid embeds in this grid by duplicating each entry at four times its integer height, up to a common rotation of the longitude origin.

The search started with the earlier profiles, which in turn were obtained from [Marseille Team Maths](https://hexagonmath.org/2612.01243v1), [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). I alternated between the two responses, evaluating changes on the finer height lattice using Fourier synthesis. Linear programs selected mixtures for successively larger sets of low harmonics. The last optimization combined two candidate sets and changed the mixture of conditional latitude distributions, using the conditional sampling idea of [Sebastian Pokutta](https://lemmata.iol.berlin/grothendieck-lower-bounds/profile-latitudes). All optimization was numerical. The saved data alone suffice for verification.

The [response calculation](../response/README.md#the-polynomial-and-the-locality-test) applies to this law with the same 4,001 integer character weights. Let $c_{in}$ be the degree-$`n`$ projection inner product of the two signs in component $i$. With the joint probabilities $p_{ij}$, latitude cosines $t_j$ and character multipliers $F_n$, the local polynomial has coefficients

```math
a_n=F_n\sum_i c_{in}\sum_j p_{ij}P_n(t_j),\qquad n=1,3,\ldots,7999.
```

Each term is obtained by a latitude average, a central rotation and a common uniform rotation, all local operations with shared randomness. The finite Bell score inequality proved in the [earlier note](../response/README.md#a-finite-proof-of-the-harmonic-score-bound) gives $`v_{\rm proj}\ge a_1-\sum_{n\gt 1}|a_n|`$. The following two sections justify the changes in evaluating that expression.

## Computing the projections by a stable recurrence

[dense.cpp](dense.cpp) uses all odd degrees through 1,023. Fix a nonnegative height $t=j/512$, write $q=\sqrt{1-t^2}$, and use the associated Legendre functions with the Condon–Shortley sign. Let

```math
A_{n,m}(t)=\sqrt{\frac{(n-m)!}{(n+m)!}}P_n^m(t),
 \qquad U_{n,m}(t)=\int_t^1 A_{n,m}(s)\,ds
```

for $0\le m\le n$. Extend $A_{n,-m}=(-1)^m A_{n,m}$ and set missing orders to zero. For a sector sign the complex coefficient is

```math
\frac{\mathrm{sinc}(m\pi/N)}N\sum_{j=0}^{N-1}
 I_{n,m}(h_j/512)\exp(-2\pi\mathrm i\,m j/N),
 \quad I_{n,m}(t)=\sqrt{2n+1}\,U_{n,m}(t).
```

This is the [sector integral](../NOTE.md#rebuilding-the-projections) with the new grid. For odd $`n`$, $I_{n,m}(-t)=I_{n,m}(t)$ at even $m$ and $2I_{n,m}(0)-I_{n,m}(t)$ at odd $m$. Multiply the real and imaginary parts of the two signs' coefficients, sum them, and count each $`m\gt 0`$ twice. This gives $c_{in}$. Average the two squared norms to obtain $e_{in}$.

### Raising all orders at once

The new calculation avoids the growth of independent interval widths by controlling the Euclidean error over an entire degree. Start at $A_{0,0}=1$. With $x_m=A_{n-1,m}(t)$,

```math
2n A_{n,m}=2t\sqrt{n^2-m^2}\,x_m
 -q\sqrt{(n+m)(n+m-1)}\,x_{m-1}
 +q\sqrt{(n-m)(n-m-1)}\,x_{m+1}.
```

To derive this, differentiate $`P'_n=tP'_{n-1}+nP_{n-1}`$ another $m-1$ times. For $`m\gt 0`$ this yields
$P_n^m=tP_{n-1}^m-(n+m-1)qP_{n-1}^{m-1}$. The Legendre equation differentiated $m-1$ times gives

```math
q\big(P_{n-1}^{m+1}+(n-1+m)(n-m)P_{n-1}^{m-1}\big)
 =-2mtP_{n-1}^m.
```

Substitution and normalization give the displayed recurrence. For $m=0$ use $P_n=tP_{n-1}-(1-t^2)P_{n-1}'/n$. The extension to negative orders is preserved term by term under reflection.

Here is why the map $x\mapsto A_n$ has norm at most one. At order $m$ put

```math
u=\sqrt{n+m},\quad v=\sqrt{n-m},\quad
 a=\sqrt{n+m-1}\,x_{m-1},\quad b=\sqrt{n-m-1}\,x_{m+1},
```

with a missing neighbor's entire term defined as zero. Write $x=x_m$, $z=tux+qb$, $w=tvx-qa$. The numerator in the recurrence is $vz+uw$. Its companion is $uz-vw$. Define $F(a,b)=2nq^2(b^2-a^2)+4ntqab$. Direct expansion gives

```math
(vz+uw)^2+(uz-vw)^2=(2n)^2x^2+F(ux,b)-F(a,vx).
```

The positive boundary term of one row is the negative boundary term of the next. Both exterior terms vanish because the input is zero outside $|m|\le n-1$. Sum the identity for $-n\le m\le n$ and drop the companion squares. This proves contraction and, by induction from degree zero, $|A_{n,m}|\le1$. In particular $|U_{n,m}(t)|\le1$ for $t\ge0$.

### Integrating and bounding rounding errors

At odd $`n`$ the diagonal is

```math
U_{n,n}=-\sqrt{(2n-1)!!/(2n)!!}\,B_{n+1},
 \quad B_k=\int_{\arcsin t}^{\pi/2}\cos^k(s)\,ds .
```

Start at $B_0=2\arctan(q/(1+t))$ and use $(n+1)B_{n+1}=nB_{n-1}-tq^n$. For $`m\lt n`$ the [integrated associated Legendre recurrence](../NOTE.md#rebuilding-the-projections), after normalization, gives

```math
U_{n,m}=
 \frac{(2n-1)q^2 A_{n-1,m}}{(n+1)\sqrt{n^2-m^2}}+
 \frac{n-2}{n+1}\sqrt{\frac{(n-1)^2-m^2}{n^2-m^2}}\,U_{n-2,m}.
```

The last term is zero when $m=n-1$, including $n=1$. Both scalar factors multiplying $q^2A$ and $U$ lie between zero and one.

The scale for the recurrence is $Q=2^{96}$. All square roots of rational coefficients are rounded down with integer square root. The diagonal uses outward GMP intervals on a $2^{-256}$ grid, with the width checked before conversion. When a diagonal interval for the unsigned magnitude straddles zero the code may use zero, since the true magnitude is nonnegative. The diagonal error is at most $2/Q$. The trigonometric and arctangent enclosures use the same half-angle identities and alternating remainder as the original sector verifier.

For signed fixed-point multiplication split each integer at $B=2^{48}$ as $Bu+x$, $`0\le x\lt B`$. The code forms $uv+\lfloor(uy+vx)/B\rfloor$ for operands $Bu+x,Bv+y$. The discarded terms are less than two units in total, also for negative operands. The following estimates are in units of $1/Q$.

* Assuming the previous entries have magnitude at most two, each inner product of a rounded scalar with an entry has error at most four relative to using the exact scalar on the same stored entry. The difference of two such products has magnitude below five. Multiplication by $q$ adds at most seven units. The term involving $t$ has error at most six since $t$ is exact. A budget of 32 units per output component suffices.
* There are at most 2,047 signed orders. The one-step Euclidean error is below $46\cdot32$. Contraction gives accumulated error below $`1023\cdot46\cdot32\lt 2^{21}`$. This also justifies the assumed magnitude bound inductively.
* In an integral step $q^2$ is exact. Two scalar roundings and three products together add at most 16 units beyond the propagated error of the inputs. There are at most 512 steps, giving accumulated error at most $`2+512(2^{21}+16)\lt 2^{31}`$. This maintains the magnitude bound of two. After the factor $`\sqrt{2n+1}\lt 46`$ the error is below $2^{38}$ units.
* Conversion to $S=2^{45}$ rounds to nearest, so the resulting error on positive heights including zero is below $0.501/S$. Reflection at negative heights increases this to at most $`3\cdot0.501/S\lt 2/S`$. The remaining trigonometric factors are each within $2/S$. The [component error calculation](../NOTE.md#rebuilding-the-projections) therefore still gives $16/S$.

All recurrence operands have magnitude below 64 before scaling by $Q$. The high signed limbs fit in 55 bits and the low limbs in 48 bits. All products and sums in the split multiplication fit signed 128-bit integers. Reflection of a negative-height term uses weights of absolute sum at most three. Thus grouped Fourier weights are bounded by $`3N(S+1)\lt 2^{58}`$ and their dot products with the vertical grid by $`3N(S+1)2S\lt 2^{105}`$. Each scaled component is checked against $3S$, and fewer than 4,096 terms per degree enter the 128-bit accumulators. The saved intervals have scale $2^{51}$.

## Combining three sign constraints per component

Let $B_n$ be the certified lower bound on $e_n$ through degree 1,023 for one pair, zero afterward, and let $r=1-\sum B_n$. Drop the pair index. Write $C_n$ for an upper bound on $F_n|\sum_j p_jP_n(t_j)|$ in the unpaid degrees $1025,1027,\ldots,7999$, zero elsewhere. As $|c_n|\le e_n$, the tail costs at most $\sum_n(e_n-B_n)C_n$. All sums here use odd degrees.

For each positive angle parameter $\delta$ set $t=1-\delta/10^{12}$, $u=2t^2-1$. Three consecutive directions on a great circle give the [sign constraint](../NOTE.md#a-constraint-on-where-tail-energy-can-lie)

```math
D_n(t)=1-2P_n(t)+P_n(u), \qquad \sum_n e_nD_n(t)\ge0.
```

[prices.json](prices.json) gives three integer pairs $[\delta_j,w_j]$ per component. The nonnegative multipliers are $\lambda_j=w_j\max_n C_n/10^6$. Set $Z_n=\sum_j \lambda_j D_n(t_j)$, where the $t_j$ in this paragraph are the angles' cosines. For any upper bound $U$ on **every** $C_n+Z_n$,

```math
\sum_n (e_n-B_n)C_n
 \le rU+\sum_n B_n Z_n.
```

Indeed, add $\sum e_n Z_n\ge0$ and split off $B_n$. The verifier also permits the plain bound $r\max C_n$ for each pair. The prices were found by numerical linear programming, then rounded to integers. Their accuracy as optimizers is immaterial.

### Controlling degrees above 7,999

The earlier upper estimate $D_n\le4$ can lose precision. At $`|x|\lt 1`$ use the energy

```math
E_m(x)=(1-x^2)P_m(x)^2+(P_{m-1}(x)-xP_m(x))^2.
```

By symmetry of the quadratic expression in the two successive values and the recurrence,
$P_{m+1}-xP_m=\frac{m}{m+1}(xP_m-P_{m-1})$, so $E_{m+1}\le E_m$. Thus for $k\ge m=7999$,

```math
|P_k(x)|\le H(x)=\min(1,\sqrt{E_m(x)/(1-x^2)}).
```

Above the cutoff $C_k=0$, so one may use $\sum_j\lambda_j[1+2H(t_j)+H(2t_j^2-1)]$ as the far-degree bound in the maximum defining $U$. All smaller odd degrees, including the known ones, are checked individually. In particular there is no truncation of the sign constraint at degree 7,999.

Both verifiers propagate a rounding budget $n(n+1)/2$ mesh units for $P_n$. To see this, a one-unit perturbation in degree $j$ with previous error zero propagates with quadratic energy at most one by the same identity. Consecutive errors $e_k,e_{k-1}$ for that perturbation satisfy $|e_k-xe_{k-1}|\le1$. Therefore $|e_n|\le n-j+1$, and summing over perturbations gives the stated budget. This argument also covers $x=\pm1$.

[verify_dense.py](../verify_dense.py) reconstructs the penultimate value from the last two odd degrees by
$(2m-1)xP_{m-1}=mP_m+(m-1)P_{m-2}$. For $x=a/b$, the mesh numerator for $b(P_{m-1}-xP_m)$ uses multipliers $(m-1)b^2$ and $mb^2-(2m-1)a^2$ divided by $(2m-1)a$. Round errors up using the absolute multipliers. [cross_dense.py](../cross_dense.py) computes the penultimate value directly. Both use integer square roots with outward rounding.

## Results and independent checks

All entries in this table are integer multiples of $10^{-24}$. Subtract the residual and exactly one of the tail estimates from the first coefficient.

| Quantity | Integer |
|---|---:|
| Lower first coefficient | 691979399732257324887814 |
| Upper absolute residual through degree 1,023 | 548954057453775980 |
| Upper plain tail cost | 486063406376775772 |
| Upper corrected tail cost | 462030803713397021 |
| Lower visibility before correction | 691978364714793494336062 |
| **Lower visibility after correction** | **691978388747396157714813** |

The main replay uses integer convolution, a decimal Legendre mesh and products of interval endpoints. The other uses direct character sums, a binary mesh and symmetric product errors. They share the [signs](signs.json), [interval data](coefficients.txt), integer rotation weights and prices. They check both lower numerators exactly. The uncorrected bound already improves the earlier certificate.

As a development cross-check I compared the new vertical integrals to the original high-precision recurrence for the 255 signed heights of the old grid at all orders, and all 1,023 signed heights at orders 0 through 39. The 66,977,280 and 20,562,300 comparisons differed by at most two $2^{-45}$ units. These checks overlap. An embedded older pair also gave overlapping product intervals for all 512 odd degrees. The analytic error bound above applies to the full calculation independently of these diagnostics.

## Adding an equatorial strip

The [limit calculation](LIMIT.md#a-response-outside-this-family) suggests looking beyond signs with one threshold per longitude. Let $u$ be the vertical coordinate and $h=9/2048$. Take the same response on each side. Start with $\mathrm{sign}(u)$ and reverse its answer when $`|u|\lt h`$. This odd sign has three transitions in each meridian. Boundary values do not affect the projections.

For odd $`n`$ set

```math
R_n(x)=\int_x^1 P_n(u)\,du
 =\frac{P_{n-1}(x)-P_{n+1}(x)}{2n+1}
 =\frac{P_{n-1}(x)-xP_n(x)}{n+1}.
```

The first equality after the integral follows from the derivative of the Legendre difference, the second from Bonnet's recurrence. Only order zero survives the longitude integral. With probability area measure, integrating the odd sign against $`\sqrt{2n+1}\,P_n`$ gives $\sqrt{2n+1}(2R_n(h)-R_n(0))$. Thus the product and average energy for this pair are both

```math
c_n=e_n=(2n+1)\left(2R_n(h)-R_n(0)\right)^2.
```

[strip.py](../strip.py) evaluates the first difference formula by scaling $P_k$ by $4096^k$ and checking exact divisibility at every recurrence step. It separately evaluates the last formula with rational arithmetic. Both must give the same outward intervals on the $2^{-51}$ grid for all 512 degrees.

The [new mixture](strip.json) replaces all weights in [signs.json](signs.json) and uses its latitude list in the same order. The first 178 rows retain their signs and three tail multipliers. Row 179 is the strip and uses the plain tail estimate. Both the signs and the latitude averaging in this row are valid bounded local responses. The 4,042 positive weights sum to $9999999999999999629$, of which $18188736732106$ belongs to the new pair. The search priced each component using its corrected tail cost when selecting weights. The checks reconstruct the costs from the rounded weights.

| Quantity with strip | Integer in units of $10^{-24}$ |
|---|---:|
| Lower first coefficient | 691979399906070189138850 |
| Upper absolute residual through degree 1,023 | 549130094407507887 |
| Upper plain tail cost | 486048427594113753 |
| Upper corrected tail cost | 462015430659134772 |
| Lower visibility before correction | 691978364727548187517210 |
| **Lower visibility after correction** | **691978388760545122496191** |

The gain over the sector mixture is $0.000000000013148964781378$. The separate score above $0.69220053$ in [the limit calculation](LIMIT.md#a-response-outside-this-family) only shows that this sign lies outside the earlier family.

## Replay

From `oqm-n11` with Python 3.9 or later, run

~~~sh
python3 -B -m unittest test_dense
python3 -B verify_dense.py
python3 -B cross_dense.py
python3 -B fixed_shapes.py
python3 -B strip.py
~~~

The checks use only the standard library and the saved inputs. To reconstruct every projection from the heights, use a C++17 compiler with 64-bit `long`, 128-bit integers, arithmetic right shifts and GMP with its C++ wrapper. The replay needs about 1.1 GB of temporary disk space. On macOS with Homebrew, from the same directory, run

~~~sh
gmp_prefix="$(brew --prefix gmp)"
scratch="$(mktemp -d)"
clang++ -O3 -std=c++17 -isystem "$gmp_prefix/include" -L"$gmp_prefix/lib" dense/dense.cpp -lgmpxx -lgmp -o "$scratch/dense"
python3 -B verify_dense.py --profiles "$scratch/dense"
~~~

On Linux with GMP in the standard search path, use `g++ -O3 -std=c++17 dense/dense.cpp -lgmpxx -lgmp -o "$scratch/dense"` instead of the compiler command. The Python driver builds a fresh table in a temporary directory, checks the native binary digest on little-endian hosts and requires byte-for-byte agreement with the text intervals. No download or numerical solver is involved.

## Lean scope

[Stability.lean](../N11/Dense/Stability.lean) proves the row identity, the norm inequality after summation, linear accumulation of a local error bound, and the error inequality for the two discarded terms of the split multiplication. [Envelope.lean](../N11/Dense/Envelope.lean) proves that a bound on the last energy controls every future value of a sequence satisfying Bonnet's recurrence.

[Endpoint.lean](../N11/Dense/Endpoint.lean) uses the earlier [response theorem](../N11/SignAveraging.lean). The inputs are the measurable response identity, the lower estimate on the first coefficient with the strip and an absolute residual bounded by $(549130094407507887+462015430659134772)/10^{24}$. Under those assumptions Lean proves locality at $0.691978388760545122496191$ and $`K_G(3)\lt 1.445131837`$. The two integer verifiers supply the numerical part of those assumptions.

[Functional.lean](../N11/Dense/Functional.lean) treats the [limit for a fixed family](LIMIT.md). It bounds interpolation error from a second derivative bound and shows how a pointwise score inequality limits every probability mixture. The Fourier curvature calculation and the interval checks for these particular pairs remain external.

To run the [dense audit](../audit_dense.py) from the N11 root after `lake exe cache get`, use

~~~sh
python3 -B audit_dense.py
~~~

The [earlier verification record](verification.txt) used a combined file. The current audit checks the modules individually. The implementation of the projection recurrences, the numerical inequalities and the integral representation for these particular signs are outside Lean. The lower-bound calculation is independent of the [upper-bound argument](../upper/README.md), which now has a local check for the small-moment case.
