# A lower bound for projective locality of the noisy singlet

*Local research note. This is partial progress on [N11](https://openquantumproblems.com/p/N11). The exact threshold remains open. The argument concerns single-copy local projectors with no postselection.*

The [later response certificate](response/README.md) improves the bound by changing the sign profiles and rotation weights. This note records the earlier 92-pair calculation and the projection method used in both versions.

## Statement and provenance

Write $v_*$ for the supremum of the visibilities $v$ for which
$\rho_v=v|\psi^-\rangle\langle\psi^-|+(1-v)I/4$ gives a local table in every finite projective experiment. The computation below gives

```math
v_*\ge 0.691955446332438414673519,\qquad K_G(3)<1.445179752.
```

We replace the joint sampling law of [Pokutta, §2](https://lemmata.iol.berlin/grothendieck-lower-bounds/profile-latitudes). Its published visibility margin is $0.691938456143579654902482$. The input signs, harmonic construction and method of bounding spherical integrals are due to [Marseille Team Maths, §§10–11 and the projection appendix](https://hexagonmath.org/pdf/2612.01243v1). The changes here are a calculation through degree 1,023, a new joint distribution on profiles and latitudes, and a constraint on the unused spectral energy derived from sign disagreements. All numbers are for the data linked in the [reproduction instructions](README.md).

[The companion lower bound on the constant](https://lemmata.iol.berlin/grothendieck-lower-bounds/) gives $`K_G(3)\gt 1.44434386422`$, hence $`v_*\lt 0.692355903`$. We have not rerun that separate lower-bound search. Thus there is still room between the two endpoints. This note gives no corresponding lower bound for arbitrary POVMs.

## Why the constant controls all projective experiments

For a finite real matrix $A$, let $C$ be the maximum of $\sum A_{ij}s_i t_j$ over two sign lists. Let $Q$ be its maximum with $s_i t_j$ replaced by $x_i\cdot y_j$ for unit three-vectors. Maximizers exist by compactness. If $C=0$, sign products span the table space and $A=0$. The real order-three constant is the supremum of $Q/C$ for nonzero matrices.

A qubit projective measurement, after deleting null outcomes, is either constant or a spin measurement. The spin probabilities are $`(1-abv\,x_i\cdot y_j)/4`$ for $`a,b\in\{-1,1\}`$. Any convex mixture of sign products with means $v x_i\cdot y_j$ gives those probabilities by multiplying both responses by a fresh common fair sign and reversing the second. Conversely those probabilities recover the same sign correlations. Separation of the finite sign polytope therefore says precisely that $vQ\le C$ for every $A$. This is the [Acín–Gisin–Toner reduction](https://arxiv.org/abs/quant-ph/0606138). In particular the boundary is local, even if the supremum defining the constant is never attained by a finite experiment.

## Rounding at an optimizer

For optimizing directions define $S_n=\sum A_{ij}P_n(x_i\cdot y_j)$ using $P_n(1)=1$. In particular $S_1=Q$. We recall why $|S_n|\le Q$ for $n\ge1$ in dimension three. Perturb each vector tangentially by $\epsilon u_i$ or $\epsilon v_j$ and renormalize. The nonpositive quadratic coefficient with both choices of the sign on Bob's side gives

```math
2\left|\sum A_{ij}u_i\cdot v_j\right|
 \le \sum_i \lambda_i |u_i|^2+\sum_j\mu_j|v_j|^2,
```

where $\lambda_i$ and $\mu_j$ are row and column sums of the entries $A_{ij}x_i\cdot y_j$. Both totals are $Q$. For a nonconstant homogeneous harmonic polynomial $p$ of degree $`n`$, the tangent field $W(x)=x\times\nabla p(x)$ has harmonic components of that degree since infinitesimal rotations commute with the Laplacian. Use $W(Rx_i)$ and $W(Ry_j)$ transported back by $R^{-1}$ for a common Haar rotation $R$. The addition formula gives the mean inner product $bP_n(x_i\cdot y_j)$ and mean squared norms $`b=\int |W|^2 d\sigma\gt 0`$, with $\sigma$ probability surface measure. Average the two signed inequalities and divide by $2b$.

A random pair of signs with rotation-invariant correlation $\sum_{n\text{ odd}}a_nP_n(t)$ has score at most $C$. Consequently

```math
\left(a_1-\sum_{n\ge3}|a_n|\right)Q\le C.
```

It suffices to bound this parenthesis from below. The optimizer entered only in the harmonic estimate, so the argument is uniform over all matrix sizes.

## Data and rotation law

For each of 92 pairs $f_i,g_i$ the longitude is split into $N=1024$ sectors centered at $2\pi j/N$. The sign is positive above the prescribed height $h_j$ and negative below it. Heights are multiples of $1/128$ with $h_{j+512}=-h_j$. Null boundaries have no effect. Write $\Pi_n$ for degree-$`n`$ orthogonal projection on the sphere, and set

```math
c_{in}=\langle\Pi_n f_i,\Pi_n g_i\rangle,\qquad
 e_{in}=\tfrac12(\|\Pi_n f_i\|^2+\|\Pi_n g_i\|^2).
```

Only odd degrees occur. Parseval and Cauchy–Schwarz give $\sum_n e_{in}=1$ and $|c_{in}|\le e_{in}$.

Choose a pair $i$ and latitude $t_j$ with joint probability $p_{ij}$. On one side average the response over the circle at dot product $t_j$ from the requested setting. This bounded mean is implementable as a sign using a local random coin. For a finite experiment all these coins can be drawn in advance. The degree multiplier is $P_n(t_j)$. Also rotate that side by a random rotation with Haar density proportional to $(\sum_{k=0}^{4000} b_k\chi_k)^2$ using the supplied nonnegative integers and the degree-$`k`$ characters of $SO(3)$. Character orthogonality normalizes by $\sum b_k^2$. The tensor product of degrees $k,l$ contains exactly one copy of every degree from $|k-l|$ to $k+l$. Centrality then gives the scalar multiplier

```math
F_n=\frac{\sum_{|k-l|\le n\le k+l}b_k b_l}{(2n+1)\sum b_k^2}.
```

A final shared Haar rotation and the addition theorem yield
$a_n=F_n\sum_i c_{in}Y_{in}$ where $Y_{in}=\sum_j p_{ij}P_n(t_j)$. The weights in $Y$ already include the pair probability. Since the signs are odd, only degrees 1 through 7,999 with odd index need to be scored.

## Selecting the joint law

The [integer weights](law.json) use 82 of the 92 profile pairs and 153 rational latitude cosines. There are 1,636 positive entries. Each point is the listed integer divided by $10^{16}$. Normalize the entire weight table once, including all its rows, by the sum of all entries.

I used column generation. A column consists of a profile and a conditional distribution of latitudes. For each candidate column the low harmonics are linear in that distribution. I subtracted a charge equal to the unused energy times the largest absolute filtered latitude moment beyond degree 1,023. I then optimized a mixture of columns by linear programming, introducing a variable for each absolute residual. The dual prices on the residuals give a new linear score for each profile. Maximizing that score minus the tail charge over the latitude simplex gives new columns, with one auxiliary variable for the maximum. The candidate grid includes the reference points and rounded cosines at angular spacing 0.00018 radians. I combined all columns of each profile and rounded the joint weights to nonnegative integers.

The search uses floating point and is only a way to choose data. The full table is supplied. The integer check starts from these weights, recomputes every harmonic estimate after combining columns, and applies the disagreement correction independently to each profile. It does not rely on optimality, feasibility tolerances or a dual certificate from the search.

## A constraint on where tail energy can lie

For any three signs $a,b,c$ the inequality $1-ab-bc+ac\ge0$ is the triangle inequality for disagreement. Use the values of the same sign function at three successive points on a great circle with equal angular separation $\theta$, then apply one common random rotation. For $t=\cos\theta$, the expected adjacent product is the series of projection energies times $P_n(t)$, by the addition formula. The endpoint product uses $2t^2-1$. Averaging the two inequalities for $f_i$ and $g_i$ proves

```math
\sum_n e_{in} D_n(t)\ge0,\qquad D_n(t)=1-2P_n(t)+P_n(2t^2-1).
```

This holds for the full energy series, including degrees where $F_n=0$. It converges absolutely since $|P_n|\le1$.

Fix the pair and suppress $i$. Let $B_n$ be certified lower bounds on $e_n$ for $n\le1023$ and zero elsewhere. Put $r=1-\sum B_n$. Choose $C_n$ bounding $F_n|Y_n|$ for odd $`1023\lt n\lt 8000`$ and zero elsewhere. For $w\ge0$ and any $U\ge C_n+wD_n(t)$ for every odd degree,

```math
\sum_{n>1023}F_n|Y_n c_n|
 \le \sum_n(e_n-B_n)C_n
 \le rU+w\sum_n B_nD_n(t).
```

Indeed, add the nonnegative quantity $w\sum e_nD_n(t)$ to the middle expression and split $e_n$ into $B_n$ and the remainder. Known low-degree energy is used only once. The verifier includes all low degrees in the maximization of $U$ and includes $4w$ for all degrees beyond the cutoff. It takes the best certified estimate separately for each pair, including $w=0$. Its tested $w$ values are $0.240$ and $0.247$ times the profile's peak cost. The values $1-t$ are the integers in `ANGLES` divided by $10^{12}$. The parameter search never has to prove optimality.

## Rebuilding the projections

In the standard complex spherical harmonic basis normalized for probability measure, put
$`I_{nm}(h)=\sqrt{(2n+1)(n-m)!/(n+m)!}\int_h^1 P_n^m(z)\,dz`$.
For either sign at positive degree, its coefficient with $m\ge0$ is

```math
\frac{\mathrm{sinc}(m\pi/N)}{N}
\sum_{j=0}^{N-1} I_{nm}(h_j)\exp(-2\pi\mathrm{i}mj/N),
```

where $\mathrm{sinc}(u)=\sin(u)/u$, continued at zero. This follows by integrating $`2\mathbf{1}_{z\gt h_j}-1`$ in $`dz\,d\phi/(4\pi)`$. The constant part vanishes. Combine real and imaginary products, using multiplicity two for $`m\gt 0`$ by conjugate symmetry. At $m=0$ take just the real part.

For clarity, the recurrence implemented in [profiles.cpp](profiles.cpp) uses $J_n=P_n^m(h)/(2m-1)!!$ and $L_n=\int_h^1P_n^m(z)dz/(2m-1)!!$. Let $q=\sqrt{1-h^2}$ and $B_j=\int_{\arcsin h}^{\pi/2}\cos^j(u)du$. Integration by parts gives $B_0=2\arctan(q/(1+h))$, $B_1=1-h$ and $j B_j=(j-1)B_{j-2}-hq^{j-1}$. The initial pair is

```math
J_m=(-1)^m q^m,\quad J_{m+1}=(2m+1)hJ_m,\quad
L_m=(-1)^m B_{m+1},\quad L_{m+1}=(-1)^m(2m+1)q^{m+2}/(m+2).
```

For $n\ge m+2$ use

```math
(n-m)J_n=(2n-1)hJ_{n-1}-(n+m-1)J_{n-2},
```
```math
(n+1)(n-m)L_n=(2n-1)q^2 J_{n-1}+(n-2)(n+m-1)L_{n-2}.
```

The latter follows by integrating the derivative of $(1-z^2)P_{n-1}^m(z)$ and eliminating $zP_{n-1}^m$ by the first recurrence. For negative heights use parity about zero. The code keeps two consecutive orders in degree, then sums equal-height contributions with integer Fourier weights.

All radicals, trigonometric factors and recurrences use outward intervals at scale $2^{1800}$. Integer square roots enclose radicals. The arctangent uses a half-angle reduction and a bounded alternating series. Longitudes use dyadic half angles. The largest order is $`m=1023\lt N`$, so the sinc factor remains positive even for $`m\gt N/2`$.

Each interval is checked to have width at most $1/S$ for $S=2^{45}$ before rounding down its lower endpoint. Each converted factor has error at most $2/S$. The integral magnitude is at most 2 by Cauchy–Schwarz and the longitude factors have magnitude at most 1. Thus before averaging the product error is at most $(6+4/S)/S$. The first truncation adds at most $1/S$. Multiplication by the approximate sinc adds at most $(2+8/S)2/S$, and final truncation adds at most $1/S$. The resulting component lies within $16/S$ of its stored value. The dot product of two stored components $a,b$ in integer units has error at most $16(|a|+|b|+16)$. Squaring $\max(0,|a|-16)$ bounds the corresponding energy from below. The code divides by $S^2$ with outward rounding onto a $2^{-51}$ mesh, including the factor one half for the averaged energy.

Grouped trigonometric sums are below $`N(2S+1)\lt 2^{57}`$ in magnitude. Dot products are bounded by $`N(2S+1)^2\lt 2^{103}`$. Each post-truncation component is explicitly checked against $3S$. Fewer than 4,096 real component terms, counting multiplicities, contribute to each profile degree, so the product, energy and error accumulators fit signed 128-bit arithmetic. The high-precision recurrence itself uses unbounded GMP integers.

## Rounding the certificate

[verify.py](verify.py) uses only integers to decide inequalities. Integer digit packing performs convolution without carries by choosing a base exceeding the largest possible coefficient. In the numerator of $F_n$, take all terms with $|k-l|\le n$ and subtract those with $`k+l\lt n`$.

For the Legendre recurrence round each step down at scale $10^{32}$. For one error $\delta$ inserted at degree $j$, propagate consecutive values $(u,v)$ by the exact recurrence. The energy $u^2+v^2-2tuv$ equals $(1-t^2)v^2+(u-tv)^2$. The next pair has the same first summand in this expression with the square multiplied by $(k/(k+1))^2$ at step $`k`$. Energy never grows, so each new absolute value is at most the previous one plus $|\delta|$. This includes $t=\pm1$. Adding all local errors by linearity gives the bound $n(n+1)/(2\cdot10^{32})$. Both cosines in the sign constraint are evaluated as exact rationals.

At each low degree the verifier takes all endpoint products before summing over profiles. It rounds the first coefficient down and every absolute error contribution up. The two columns compare the original joint law and the new law in units of $10^{-24}$.

| Quantity | Reference law | New law |
|---|---:|---:|
| First coefficient, lower | 691942843201062390538640 | 691961270894980839053120 |
| Absolute residual through degree 1,023, upper | 1422076006230031112 | 5596455005528453776 |
| Unconstrained tail, upper | 1237576708669808486 | 234633557760238272 |
| Tail using sign disagreements, upper | 1206341222622933408 | 228107536895925825 |
| Certified visibility, lower | 691940214783833537574120 | 691955446332438414673519 |

For a cross-check, I adapted the reference archive’s direct character-sum calculation to the new cutoff and coefficient scale. It reproduced all three terms before the sign correction. A separate implementation of the sign correction with a $10^{-36}$ recurrence mesh gave the same upper tail integer as the $10^{-32}$ verifier. With the coarser $10^{-28}$ mesh the outward bound was one unit larger, changing the lower margin by $10^{-24}$. These checks use the same projection table.

The reciprocal comparison uses cross multiplication. These are computer-assisted estimates. The sign inequality and several supporting arguments have Lean proofs. The spherical harmonic analysis and integer certificate have not been formalized end to end.
