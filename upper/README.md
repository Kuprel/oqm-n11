# N11 upper bound from sign autocorrelations

The goal is the projective visibility of a single two-qubit Werner state. This is a local, computer-assisted improvement to the angular part of [Sebastian Pokutta’s dyadic rotation bound](https://lemmata.iol.berlin/grothendieck-lower-bounds/dyadic-rotations). The [small-moment estimate](MOMENTS.md) is now checked locally. The remaining numerical input is the cap estimate from that work. Its exhaustive rotation search has not been rerun here. The exact threshold is still open.

## What the calculation adds

For any measurable odd sign $g$ on $S^2$ with probability area measure, let $`p_l=\|g_l\|_2^2`$ be its squared projection onto the spherical harmonics of degree $l$. The existing angular argument gives an error of the form $C+\sum_l\beta_l p_l$ with eleven nonnegative coefficients. Maximizing over $p_1\le 3/4$ and $\sum p_l\le 1$ allows all the remaining energy to concentrate at one degree.

Here the entire linear expression is maximized **exactly** over odd signs for the verified coefficients. A hemisphere is a maximizer of this error term. The conclusion concerns the error term alone. The full Bell score contains other terms and inequalities.

### A polynomial test for the maximizer

Let $P_l(1)=1$ normalize the Legendre polynomials. Write $C_g(t)$ for the mean of $g(Rx)g(Ry)$ over uniform rotations with $x\cdot y=t$. The spherical addition theorem gives

```math
C_g(t)=\sum_{l\ \mathrm{odd}}p_lP_l(t).
```

Indeed rotation averaging kills cross terms between different degrees, and within one degree it gives a scalar multiple of the invariant kernel. At $t=1$ this scalar in front of $P_l$ is $p_l$. The expansion for finite projections passes to the limit by Cauchy–Schwarz, uniformly in $t$, since each rotated point has uniform marginal. Also $\sum p_l=1$ and $|P_l|\le1$.

Take three consecutive points on a great circle at step angle $\arccos t$ for $0\le t\le1$. For signs $a,b,c$, one has $ab+bc-ac\le1$. Rotating the triple yields

```math
2C_g(t)-C_g(2t^2-1)\le1.
```

Multiply by $tH(t^2)$ for a polynomial $H\ge0$ on $[0,1]$ of degree at most $d$ and integrate. Absolute convergence permits termwise integration. This gives

```math
\sum_{l\ \mathrm{odd}}\beta_l p_l \le \tfrac12\int_0^1 H(u)\,du,\qquad
 \beta_l=2\int_0^1 tH(t^2)P_l(t)\,dt
 -\tfrac14\int_{-1}^{1} H((1+x)/2)P_l(x)\,dx.
```

For odd $l$ the first integral with its factor of two equals the integral over $[-1,1]$ by parity. Its polynomial weight has degree at most $2d+1$ and the second weight has degree at most $d$. Orthogonality therefore removes **all** odd degrees above $2d+1$.

For $g(x)=\operatorname{sign}(x_3)$ the probability of disagreement is the angle divided by $\pi$, so the triangle inequality is an equality on this whole interval. The hemisphere's degree energies are

```math
p_l^{\rm hem}=(2l+1)\left(\int_0^1 P_l(t)\,dt\right)^2
 =\frac{(P_{l-1}(0)-P_{l+1}(0))^2}{2l+1}.
```

The verifier solves the eleven moment equations with $d=10$ using fractions. In the monomial basis the matrix is upper triangular by the same orthogonality argument. It checks every equation, certifies positivity by subdividing the Bernstein coefficients, and checks the integral against $\sum\beta_l p_l^{\rm hem}$ exactly. The test may fail on other choices of $\beta$. The hemisphere conclusion requires this positivity certificate.

## External inputs and normalization

The [source archive](https://lemmata.iol.berlin/build/verification-ccae20dcde0e945f2a4fb9b71f13a0f0.zip) has SHA-256 `fefcddee164a2cbc33b49fa2b649d53f0a2943a6caf0543445da9a1749c8b292`. The ten integers in `filters.C` are the first line of `rows142.txt` after the two sizes. Dividing by $10^{15}$ gives $c_l$ for $l=3,5,\ldots,21$. Write

```math
F_g=g_1+\alpha\sum_{l=3,5,\ldots,21}c_l g_l,\qquad
 B(f,g)=\langle f,F_g\rangle,\qquad M=\sup_{f,g} B(f,g)
```

over odd signs. This supremum is unchanged for odd functions bounded by one, by separately taking signs of the response fields. Replacing each input in turn by a best response shows that for positive scores we may restrict to signs of nonzero odd polynomials of degree at most 21. Let $`m(g)=\sqrt3\int xg(x)\,d\sigma(x)`$.

Pokutta's proof separates two cases. The first now has an independent local computation from the polygon weights. The second remains conditional on the published cap estimate.

1. **Small first moments.** At $\alpha_0=0.999937$, if $`\|m((f+g)/2)\|\le0.584`$, then $`B(f,g)\lt 0.691273`$. For another $\alpha$ the score changes by at most $|\alpha-\alpha_0|$ by Cauchy–Schwarz and $`\max_l |c_l|\lt 1`$. The [local verifier](moments.py) establishes the reference inequality and also gives $`B(f,g)\lt 0.691272049647`$ directly at $\alpha=0.999931$. Otherwise symmetry lets us choose $g$ with $m(g)=r e$ for a unit vector $e$ and $`r\gt 0.584`$.
2. **The cap estimate.** Set $s$ to the largest root of $P_{70}$, $\rho=0.898$, $\kappa=(1-\rho)/s^2$, $\xi=e\cdot u$ for a unit vector $u$, and $h=0.996494$. Write $Q_u$ for the probability Gauss rule of order 70 in height along $u$ with uniform longitude. Put
   ```math
   S_u(x)=\sqrt3\,r\,x\cdot(\rho e+\kappa\xi u)+\sum_{l=3,5,\ldots,21} c_l g_l(x).
   ```
   For $|\xi|\ge h$ the rotation estimate gives $|Q_u[f S_u]|\le G=0.692350000006$. This field and the cap condition are unchanged by the choice of $\alpha$. The estimate depends on the published exhaustive searches.

The remaining angular calculation can be replayed locally without the archive or an optimizer.

## Reconstructing the angular estimate

The three arrays in [angular.json](angular.json) are signed integers divided by $10^{16}$. They are Legendre coefficients of even polynomials $K,A$ of degrees at most $136,138$ and an odd polynomial $E$ of degree at most $137$, in ascending order within each parity. The zeroth coefficient of $K$ is $\alpha=0.999931$. Replace the placeholder zero for the constant coefficient of $A$ by

```math
A_0=1-(\rho+\kappa/3)\alpha-2\kappa K_2/15.
```

These coefficients were selected numerically using a second-order cone program with the hemisphere energies as trial values. Feasibility of that program is irrelevant to verification. The three polynomials are free choices subject to the degree, parity and average identities.

For $u$ a uniform axis, set $u_\perp=u-\xi e$ and

```math
W_u(x)=K(\xi) S_u(x)+\sqrt3\,r\,x\cdot[A(\xi)e+E(\xi)u_\perp].
```

Then $\mathbb E_u W_u=F_g$ since $\mathbb E[\xi^2K]=\alpha/3+2K_2/15$ and $u_\perp$ has conditional mean zero. The identity $B(f,g)=\mathbb E_u Q_u[fW_u]$ holds even for signs. Conditional on a fixed $u\cdot x$, the uniform pair $(u,x)$ is exchangeable. At fixed $x$, averaging $W_u(x)$ over the circle of $u$ at height $u\cdot x$ gives a polynomial of degree at most 138 in that height, since odd transverse powers disappear. Thus the order-70 rule integrates it exactly. By symmetry under $u\mapsto-u$, it suffices to integrate uniformly in $\xi\in[0,1]$.

### Outside the cap

Let $T$ be proportional to $(P_{70}(t)/(t-s))^2$ with integral one for $dt/2$, and $\mu_l$ its Legendre multipliers. Convolution with $T$ is denoted by $R$. It is positive, $\mu_1=s$ by orthogonality, and

```math
Q_u|R F_g|\le Q_u R |F_g|=\int |F_g|\,d\sigma\le M.
```

The middle equality follows from exactness for every translate of $T$. The polynomial arrays outside the cap are $K$, $X=A+(\rho-s+\kappa\xi^2)K$ and $Y=E+\kappa\xi K$. Inside they are $K,A,E$.

On each interval $[L,L+w]$ the verifier uses the Bernstein basis of degree $n=138$. Let $k,x,y$ be one triple of coefficients at index $i$. The basis functions are nonnegative with integral $w/(n+1)$. Under that normalized weight the mean of $1-\xi^2$ is

```math
q_i=1-L^2-2Lw(i+1)/(n+2)-w^2(i+1)(i+2)/((n+2)(n+3)).
```

Outside the cap compare this term with $(k+\delta)R F_g$ for any real $\delta$. The coefficient of $M$ is $|k+\delta|$. The remaining field has mean squared block norms $p_1 U_1$ and $p_l U_l$ where

```math
U_1=(x-s\delta)^2+q_i y^2,\qquad
 U_l=(\nu_l k-\eta_l\delta)^2,\quad
 \eta_l=|c_l|\alpha\mu_l,\quad \nu_l=|c_l|-\eta_l .
```

In the cap the coefficient of $G$ is $|k|$ and only the first block remains with $U_1=x^2+q_i y^2$.

### Young's inequality

The odd harmonics through degree 21 are jointly orthonormal under $Q_u$, so the sum of squared projections of $f$ is at most one. The first squared projection is at most $\omega=0.75025$. For completeness, write $t_j,w_j$ for the positive nodes and ordinary weights for $dt$. In a unit direction $v$ the projection is bounded by $\sqrt3 Q_u |v\cdot x|$. The Hermite polynomial interpolating $\sqrt z$ and its derivative at the 35 values $t_j^2$ majorizes $\sqrt z$ on $[0,1]$ by the negative 70th derivative and continuity at zero. Applied to $(v\cdot x)^2$ its degree is at most 138. Exactness for both axes $u,v$ bounds the projection by $\sqrt3\sum_j w_jt_j$. The verifier encloses this sum and checks the squared bound.

Apply $xy\le a_0 y^2+x^2/(4a_0)$ to the first block and use $`b_0\ge a_0\gt 0`$ on higher blocks. Since $1/a_0\ge1/b_0$, the contribution charged to the projections of $f$ is bounded by putting mass $\omega$ in degree one. The residual is bounded by

```math
\frac{\omega}{4a_0}+\frac{1-\omega}{4b_0}
 +a_0 p_1 U_1 + b_0 \sum_{l=3,5,\ldots,21}p_l U_l.
```

In the cap drop both terms involving $b_0$. Parameters may differ at every index. The $p_l$ are common to all intervals. Summing with weights $w/(n+1)$ gives the coefficients $a,b$ on $G,M$, a constant $C$ and eleven coefficients $\beta_l$ on $p_l$. Apply the integrated triangle inequality to the rounded-up $\beta_l$, which is valid since $p_l\ge0$.

## Arithmetic and final comparison

[filters.py](filters.py) uses integer endpoint intervals with denominator $10^{150}$. Newton iteration only suggests positive brackets. Endpoint signs of $P_{70}$ certify 35 disjoint positive brackets, and reflection gives all 70 roots. The rule uses the weights $2(1-t_j^2)/(70P_{69}(t_j))^2$. By Christoffel–Darboux the polynomial

```math
q(t)=\sum_{j=0}^{69}(2j+1)P_j(s)P_j(t)
```

is proportional to $P_{70}(t)/(t-s)$. Rather than divide by a near zero, the code integrates $qP_l q$ and $q^2$ in the Legendre basis using Bonnet's recurrence. Their ratio encloses $\mu_l$.

The Bernstein coefficient of the monomial $\xi^j$ at index $i$ is $\binom ij/\binom nj$. The first subdivision at $h$ uses interval arithmetic. After that split each coefficient is within one unit of a stored integer on scale $Q=10^{24}$. Bisection uses at most 138 downward-rounded midpoint steps per split and at most 20 splits per path. The resulting error is at most $D=2761$ units. The same initial unit bound holds for the stored values $s',u,v$ approximating $Qs,Q\nu_l,Q\eta_l$.

[verify.py](verify.py) proposes integers $d,A',B'$ for $\delta=d/Q$, $a_0=A'/Q$ and $b_0=B'/Q$. It tests their feasibility and evaluates each choice with integers. For stored coefficients $k',x',y'$ the absolute residuals in units of $1/Q$ are at most

```math
D+\frac{|Qx'-s'd|+|d|}{Q},\qquad
 \frac{|uk'-vd|+|k'|+|d|+D(|u|+1)}{Q},\qquad
 |y'|+D.
```

The middle expression includes the rounding cross term. The verifier rounds each of these bounds up, uses rational $q_i$, rounds charges up, and integrates with exact fractions. The cap uses $|x'|+D$ for the first quantity. No floating-point accuracy assumption enters the comparison.

[triangle.py](triangle.py) certifies $`H\gt 0.000015`$ on $[0,1]$ and the following rational bounds are checked.

| Quantity | Upper bound |
|---|---:|
| $a$ | 0.99804508415 |
| $b$ | 0.001894280410 |
| Young constant $C$ | 0.000023657796 |
| Hemisphere cost $L=\tfrac12\int H$ | 0.000023657796 |

Since $M\ge0$ and $`b\lt 1`$,

```math
M\le\max(0.691279,aG+bM+C+L)
 \quad\Longrightarrow\quad
 M\le\max\left(0.691279,\frac{aG+C+L}{1-b}\right)
 <0.69235534478.
```

To see why $v_{\rm proj}\le M$, use any local visibility $v$ on successively finer finite nets of the sphere. Flip one outcome to get positive correlations $v x_i\cdot y_j$. Extend each deterministic sign list by constants on the corresponding measurable cells. The averaged products converge uniformly to $v x\cdot y$. The functional $B$ uses only odd degrees, so replacing each bounded response by its odd part preserves the score and bounds it by $M$. Its finite polynomial kernel makes the functional continuous under uniform convergence of the averaged products. It evaluates to $v$ on the limiting correlation, by orthogonality and the degree-one multiplier of one. This argument needs locality only for finite experiments.

Consequently, using [Acín, Gisin and Toner](https://arxiv.org/abs/quant-ph/0606138),

```math
v_{\rm proj}<0.69235534478,\qquad K_G(3)>1.4443450282.
```

The earlier dyadic bound was $`v_{\rm proj}\lt 0.692355902752`$. The change is $0.000000557972$. Combined with the [degree-2,047 certificate](../wide/README.md), the remaining interval has width $0.000373987414906505740392$. These statements concern single-copy projective tests. General POVMs have a separate threshold.

## Replay

From this directory, with Python 3.9 or newer and only its standard library, run

~~~sh
python3 -B -m unittest test_upper test_moments
python3 -B moments.py
python3 -B verify.py
~~~

The [polygon run](moments.txt) discharges the small-moment input used in the angular calculation. The [recorded angular run](verification.txt) covers 64 intervals inside the cap and 2,048 outside. Printed intermediate decimals are for inspection. Acceptance uses integer and rational comparisons.

## Scope of the Lean check

[Angular.lean](../N11/Upper/Angular.lean) proves the averaged three-sign inequality, passage from a dominated infinite series to the finite weighted sum, and the two final arithmetic implications. It takes the harmonic expansion, the values and vanishing of the integrated moments, and the score estimates as hypotheses. The Legendre computations and rotation searches lie outside Lean.

From the N11 root after `lake exe cache get`, run

~~~sh
lake env lean N11/Upper/Angular.lean
~~~

The four declarations print their axiom dependencies at the end of the file.
