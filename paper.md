# A local model for the two-qubit Werner state at visibility 0.691983842

Brett Kuprel, 22 December 2026

**Abstract.** We prove that the two-qubit Werner state with singlet weight at most $0.691983842665865390048915$ is Bell local for all projective measurements, so $K_G(3)\lt 1.445120447$. The proof is computer-assisted. Pairs of sign functions on the sphere are averaged over random rotations, and the resulting correlation is a finite Legendre sum whose coefficients are bounded with integer arithmetic. This paper contains the whole argument, including the step from finite lists of directions to all directions at once. The reduction to three bounds on the coefficients, including that step, is checked in Lean. The three bounds are checked by integer programs that use formulas and error estimates proved in this paper.

## 1. Result

Let $`\rho_v=v\,|\psi^-\rangle\langle\psi^-|+(1-v)I/4`$ with $0\le v\le1$. Two parties each hold one qubit of a single copy. Measuring spin along unit vectors $x,y\in S^2$ gives outcomes $a,b=\pm1$ with probability

```math
p(a,b\mid x,y)=\tfrac14\left(1-ab\,v\,x\cdot y\right). \tag{1}
```

The state is *projectively local* if one probability space carries random signs $A_x,B_y$, for all $x,y\in S^2$, whose joint law for each pair $(x,y)$ is (1). Let $v_{\rm proj}$ be the supremum of the $v$ for which this holds. Every projective measurement on a qubit is a relabelling of a spin measurement or has a constant outcome, so nothing is lost by using spin measurements.

Put

```math
r_0=\frac{691983842665865390048915}{10^{24}} .
```

**Theorem 1.** The state $\rho_v$ is projectively local for every $0\le v\le r_0$. Hence $v_{\rm proj}\ge r_0$ and $K_G(3)\le 1/r_0\lt 1.445120447$.

Here $K_G(3)$ is the least $K$ with $`F\big((x_i\cdot y_j)_{ij}\big)\le K\max_{\alpha,\beta}F(\alpha\beta^T)`$ for all finite lists of unit vectors in $\mathbb R^3$, all real linear functionals $F$ on tables and all sign vectors $\alpha,\beta$. Acín, Gisin and Toner [1] showed $v_{\rm proj}=1/K_G(3)$. Theorem 1 needs only the easy direction, given at the end of Section 4.

The previous published lower bounds are $0.69197438$ (Correia [2]) and $0.69197693$, from $K_G(3)\le1.44513487$ (Prospe Labs [3]). The best published upper bound is $0.6923560$ (Pokutta [4]). The exact value is open. Nothing here concerns general measurements.

**Outline.** Section 2 turns a local Legendre sum into a visibility. Section 3 builds such a sum from pairs of functions on the sphere. Section 4 passes to all directions. Sections 5 to 7 give the functions and bound the coefficients. Section 8 adds up the bounds and Section 9 says what checks each step.

**Notation.** $\sigma$ is the uniform probability measure on $S^2$, and $P_n$ is the Legendre polynomial with $P_n(1)=1$. For bounded measurable $g$ on $S^2$ let

```math
\Pi_n g(v)=(2n+1)\int g(w)P_n(v\cdot w)\,d\sigma(w),\qquad
c_n(f,g)=\int f\,\Pi_n g\,d\sigma .
```

$\Pi_n$ is the orthogonal projection onto spherical harmonics of degree $n$ by the addition theorem, so $c_n(f,g)=\langle\Pi_nf,\Pi_ng\rangle$. An $m\times m'$ table is *local* if it lies in the convex hull $\mathcal C$ of the sign products $\alpha\beta^T$. A product of two vectors with entries in $[-1,1]$ is local, because each vector is an average of sign vectors.

## 2. From a local Legendre sum to a visibility

**Proposition 2.** Let $a_1,a_3,\dots,a_N$ be real. Suppose that for all finite lists of unit vectors the table $\sum_n a_nP_n(x_i\cdot y_j)$ is local, and let $r=a_1-\sum_{n\gt1}|a_n|\ge0$. Then the table $`r\,x_i\cdot y_j`$ is local for all finite lists.

The proof uses the bound of Marseille Team Maths [5] on each harmonic at a maximizer.

**Lemma 3.** Let $F$ be a real linear functional on $m\times m'$ tables, and let the unit vectors $x_i,y_j$ maximize $F\big((x_i\cdot y_j)\big)$ with maximum $Q$. Then $|F\big((P_n(x_i\cdot y_j))\big)|\le Q$ for every $n\ge1$.

*Proof.* Take tangent vectors $u_i\perp x_i$ and $w_j\perp y_j$ and set

```math
x_i(s)=\frac{(1-s^2|u_i|^2)x_i+2su_i}{1+s^2|u_i|^2},
```

a unit vector, and likewise $y_j(s)$. Direct expansion gives

```math
x_i(s)\cdot y_j(s)+x_i(-s)\cdot y_j(-s)-2x_i\cdot y_j
=\frac{4s^2\left(2u_i\cdot w_j-(|u_i|^2+|w_j|^2)\,x_i\cdot y_j\right)}{(1+s^2|u_i|^2)(1+s^2|w_j|^2)} .
```

$F$ of the left side is at most zero by maximality. Divide by $4s^2$ and let $s\to0$ to get

```math
F\left(2u_i\cdot w_j-(|u_i|^2+|w_j|^2)\,x_i\cdot y_j\right)\le0. \tag{2}
```

Let $Y_1,\dots,Y_{2n+1}$ be a real orthonormal basis of the harmonics of degree $n$ and $f_k=Y_k/\sqrt{2n+1}$, so $\sum_kf_k(x)f_k(y)=P_n(x\cdot y)$. Let $L_x=x\times\nabla_x$ generate rotations. On a function of $x\cdot y$ we have $L_y=-L_x$, and $L_x\cdot L_x=-n(n+1)$ on harmonics of degree $n$. Therefore the tangent vectors $\tau_k(x)=L_xf_k(x)/\sqrt{n(n+1)}$ satisfy

```math
\sum_k\tau_k(x)\cdot\tau_k(y)=\frac{L_x\cdot L_y\,P_n(x\cdot y)}{n(n+1)}=P_n(x\cdot y),
```

and in particular $\sum_k|\tau_k(x)|^2=1$. Apply (2) with $u_i=\tau_k(x_i)$ and $w_j=\pm\tau_k(y_j)$ and sum over $k$. This gives $\pm2F(P_n(x_i\cdot y_j))-2Q\le0$. $\square$

*Proof of Proposition 2.* Let $F$ be any functional and $c$ its maximum on $\mathcal C$. Let $`x^*,y^*`$ maximize $F(x_i\cdot y_j)$ over lists of unit vectors of the given lengths. They exist by compactness, and the maximum $Q$ is nonnegative because replacing every $y_j$ by $-y_j$ changes the sign. The Legendre sum is local at $`x^*,y^*`$, so by Lemma 3

```math
c\ \ge\ \sum_n a_nF\big(P_n(x^*_i\cdot y^*_j)\big)\ \ge\ a_1Q-\sum_{n\gt1}|a_n|Q\ =\ rQ\ \ge\ F(r\,x_i\cdot y_j)
```

for the given lists. $\mathcal C$ is compact and convex and this holds for every $F$, so $`r\,x_i\cdot y_j`$ lies in $\mathcal C$. $\square$

## 3. The averaged model

**Lemma 4 (circle average).** For $s,t\in[-1,1]$,

```math
\frac1{2\pi}\int_0^{2\pi}P_n\!\left(st+\sqrt{1-s^2}\sqrt{1-t^2}\cos\varphi\right)d\varphi=P_n(s)P_n(t).
```

*Proof.* Fix unit vectors $e,w$ with $e\cdot w=t$. The function $v\mapsto P_n(v\cdot w)$ is a harmonic of degree $n$. Its average over rotations about $e$ is a harmonic of degree $n$ invariant under those rotations, so it is a multiple of $P_n(v\cdot e)$. At $v=e$ the multiple is $P_n(t)$. $\square$

**Lemma 5 (filter).** Let $b_0,\dots,b_M$ be real and not all zero, and set

```math
F_n=\frac{1}{(2n+1)\sum_kb_k^2}\sum_{|k-l|\le n\le k+l}b_kb_l ,\qquad 0\le n\le2M .
```

Then $F_0=1$, and $\kappa(s)=\sum_{n=0}^{2M}(2n+1)F_nP_n(s)$ is nonnegative on $[-1,1]$.

*Proof.* Only $k=l$ contributes to $F_0$. Let $U_m$ be the Chebyshev polynomials of the second kind. They satisfy $U_{2k}U_{2l}=\sum_{n=|k-l|}^{k+l}U_{2n}$ and, for $0\le c\le1$,

```math
P_n(2c^2-1)=\frac1{2\pi}\int_0^{2\pi}U_{2n}(c\cos\varphi)\,d\varphi .
```

The second identity follows by comparing coefficients. The mean of $\cos^{2j}\varphi$ is $4^{-j}\binom{2j}{j}$, and the coefficient of $c^{2j}$ on both sides is $(-1)^{n-j}\binom{n+j}{2j}\binom{2j}{j}$. Therefore

```math
\kappa(2c^2-1)=\frac{1}{\sum_kb_k^2}\cdot\frac1{2\pi}\int_0^{2\pi}\Big(\sum_kb_kU_{2k}(c\cos\varphi)\Big)^2d\varphi\ \ge0 .\qquad\square
```

**Lemma 6 (common rotation).** Let $R$ be uniform on $O(3)$ and let $f,g$ be bounded and measurable. Then for all $x,y\in S^2$

```math
\mathbb E\,f(Rx)\,\Pi_ng(Ry)=c_n(f,g)\,P_n(x\cdot y).
```

*Proof.* For a rotation $S$ about $x$ the pair $(RSx,RSy)=(Rx,RSy)$ has the law of $(Rx,Ry)$. Average over $S$. By Lemma 4 with axis $x$, the average of $P_n(RSy\cdot w)=P_n(Sy\cdot R^{-1}w)$ is $P_n(x\cdot y)P_n(Rx\cdot w)$, so $\Pi_ng(RSy)$ averages to $P_n(x\cdot y)\Pi_ng(Rx)$. The point $Rx$ has law $\sigma$. $\square$

**Theorem 7 (integral identity).** Let $(f_i,g_i)$ be finitely many pairs of measurable functions $S^2\to[-1,1]$, let $t_j\in[-1,1]$, and let $p_{ij}\ge0$ sum to one. With $F_n$ as in Lemma 5 put

```math
a_n=F_n\sum_{i,j}p_{ij}\,c_n(f_i,g_i)\,P_n(t_j),\qquad 0\le n\le2M. \tag{3}
```

Then the table $\sum_{n=0}^{2M}a_nP_n(x\cdot y)$, with $x$ and $y$ running over finite lists of unit vectors, is local.

*Proof.* For each $j$ let $h_j(s)=\sum_n(2n+1)F_nP_n(t_j)P_n(s)$. By Lemma 4 this is a circle average of $\kappa$, so $h_j\ge0$ on $[-1,1]$. Also $`\int h_j(v\cdot w)\,d\sigma(w)=1`$, since only $n=0$ survives. Hence

```math
G_{ij}(v)=\int g_i(w)h_j(v\cdot w)\,d\sigma(w)=\sum_nF_nP_n(t_j)\,\Pi_ng_i(v)
```

takes values in $[-1,1]$. As shared randomness draw $(i,j)$ with probability $p_{ij}$ and an independent uniform $R\in O(3)$. The parties use $f_i(Rx)$ and $G_{ij}(Ry)$. By Lemma 6 the mean product is $\sum_na_nP_n(x\cdot y)$. For finite lists it is an average of products of vectors with entries in $[-1,1]$, which is local. $\square$

In words, one party's function is averaged over the circle at latitude $t_j$ and then over a random rotation with density $(\sum_kb_k\chi_k)^2/\sum_kb_k^2$, where $\chi_k$ is the character of degree $k$ of $SO(3)$. A final common rotation makes the correlation depend on $x\cdot y$ alone.

## 4. From finite lists to all directions

**Theorem 8.** Let $0\le r\le1$. Suppose $`r\,x_i\cdot y_j`$ is local for all finite lists of unit vectors. Then one probability space carries random signs $A_x,B_y$ for all $x,y\in S^2$ with joint laws (1) at $v=r$.

*Proof.* Let $`\Omega=\{\pm1\}^{S^2}\times\{\pm1\}^{S^2}`$ with the product topology and coordinates $\omega_x,\eta_y$. It is compact and Hausdorff by Tychonoff's theorem. The set $\mathcal P(\Omega)$ of regular Borel probability measures is therefore compact in the weak-\* topology. For finite $X,Y\subset S^2$ let $\mathcal M(X,Y)$ be the set of $\mu\in\mathcal P(\Omega)$ with

```math
\int\omega_x\eta_y\,d\mu=-r\,x\cdot y,\qquad \int\omega_x\,d\mu=\int\eta_y\,d\mu=0\qquad(x\in X,\ y\in Y).
```

*It is closed*, because the integrands are continuous on $\Omega$ and there are finitely many conditions.

*It is nonempty.* By hypothesis the table $`(r\,x\cdot y)_{X\times Y}`$ is a finite average of sign products $\alpha_x\beta_y$. Negate $\beta$ to obtain $`-r\,x\cdot y`$. Multiply $\alpha$ and $\beta$ by one common fair random sign. The products are unchanged and the means become zero. Extend each sign vector by $+1$ to the remaining directions. The result is a finite average of point masses on $\Omega$ that lies in $\mathcal M(X,Y)$.

*Finite intersections are nonempty*, because $\mathcal M(X\cup X',Y\cup Y')\subset\mathcal M(X,Y)\cap\mathcal M(X',Y')$.

By compactness some $\mu$ lies in every $\mathcal M(X,Y)$. Under $\mu$ the coordinates $A_x=\omega_x$ and $B_y=\eta_y$ are random signs with mean zero and $`\mathbb E A_xB_y=-r\,x\cdot y`$ for all $x,y$. Two signs satisfy $`\Pr(A=a,B=b)=\frac14(1+a\,\mathbb EA+b\,\mathbb EB+ab\,\mathbb EAB)`$, which is (1). $\square$

The theorem gives existence only. It does not give a formula for the model at $r_0$, and it does not claim that $A_x$ is jointly measurable in $x$ and the random point.

**Smaller visibilities.** If $0\le v\le r$ with $r\gt0$, replace all the $A_x$ together by one independent fair sign with probability $1-v/r$. The means stay zero and the correlation becomes $`-v\,x\cdot y`$.

**The constant.** If $r\gt0$ and $`r\,x_i\cdot y_j`$ is always local, then $rF(x_i\cdot y_j)\le\max_{\alpha,\beta}F(\alpha\beta^T)$ for every $F$, so $K_G(3)\le1/r$.

*Proof of Theorem 1 from the estimates below.* Sections 5 to 8 give data for which (3) has only odd terms and $a_1-\sum_{n\gt1}|a_n|\ge r_0$. Theorem 7 and Proposition 2 make $`r\,x_i\cdot y_j`$ local for $`r=a_1-\sum_{n>1}|a_n|`$, hence for $r_0$ as well, since $0\in\mathcal C$. Theorem 8 and the two remarks finish the proof. $\square$

## 5. The sign functions and the mixture

All functions below take values $\pm1$ off a null set and are odd, $f(-x)=-f(x)$. Then $c_n=0$ for even $n$. Write

```math
e_n=\tfrac12\left(\|\Pi_nf\|^2+\|\Pi_ng\|^2\right),\qquad |c_n(f,g)|\le e_n,\qquad \sum_{n\ \mathrm{odd}}e_n=1 . \tag{4}
```

The inequality is Cauchy–Schwarz and the sum is Parseval's identity.

**Cell patterns.** Divide longitude into $N=2048$ equal sectors centered at $2\pi j/N$ and the northern half sphere into 512 bands $k/512\lt z\lt(k+1)/512$. This makes $1{,}048{,}576$ cells. A function is given by a free choice of sign on each cell and is continued to the south by oddness. In sector $j$ it is stored as its sign $s_j$ just above the equator and the heights $0\lt k_1\lt k_2\lt\dots\lt512$ at which it reverses. There are 461 pairs $(f_i,g_i)$ in [cells/patterns.txt.xz](cells/README.md). They were found by a numerical search that lets every cell flip. The proof uses only the stored integers.

**Weights.** [cells/law.json](cells/law.json) lists 12 latitude cosines $t_k$ with integer weights $q_k$ and one integer weight $w_i$ for each pair. All pairs use the same latitudes, so $p_{ik}=w_iq_k/(\sum w\sum q)$. All $t_k$ are at least $0.99997$, so this average only smooths $g$ at a small scale.

**Filter.** Take $M=4000$ and, with $D=8003$, $s=2k+1$ and $u=s(D-s)$,

```math
b_k=u\,(2D^2+3u),\qquad 0\le k\le4000 .
```

Since $F_n$ vanishes for $n\gt8000$ and even degrees drop out, only the 4,000 odd degrees from 1 to 7,999 occur in (3).

## 6. Projections of cell patterns through degree 2047

This section encloses $c_n$ and bounds $e_n$ from below for odd $n\le2047$. The results are stored as integers in units of $2^{-51}$ in [cells/coefficients.txt.xz](cells/README.md).

**Fourier form.** Let $P_n^m$ be the associated Legendre functions with the Condon–Shortley sign, $`A_{n,m}=\sqrt{(n-m)!/(n+m)!}\,P_n^m`$ for $0\le m\le n$, and $`U_{n,m}(t)=\int_t^1A_{n,m}(z)\,dz`$. In sector $j$ let $f$ change by $d_{j,l}$ at height $h_{j,l}$, where $h_{j,0}=0$, $d_{j,0}=s_j$ and $d_{j,l}=\pm2$ for $l\ge1$. For odd $n$ the southern half contributes as much as the northern half. Integrating against the normalized harmonics gives the coefficient at order $m\ge0$,

```math
\mathrm{sinc}\Big(\frac{m\pi}N\Big)\,\frac1N\sum_{j=0}^{N-1}\sum_l d_{j,l}\,\sqrt{2n+1}\,U_{n,m}(h_{j,l})\,e^{-2\pi\mathrm i\,mj/N},\qquad \mathrm{sinc}\,u=\frac{\sin u}{u}. \tag{5}
```

For two signs, multiply real parts and imaginary parts, add, and count orders $m\gt0$ twice. This gives $c_n$. The squared norms give $e_n$.

**Raising the degree.** Fix $t=k/512\ge0$ and $q=\sqrt{1-t^2}$. Extend $A_{n,-m}=(-1)^mA_{n,m}$ and put $A_{n,m}=0$ for $|m|\gt n$. With $x_m=A_{n-1,m}(t)$ the standard recurrences combine to

```math
2nA_{n,m}=2t\sqrt{n^2-m^2}\,x_m-q\sqrt{(n+m)(n+m-1)}\,x_{m-1}+q\sqrt{(n-m)(n-m-1)}\,x_{m+1}. \tag{6}
```

**Lemma 9.** For $0\le t\le1$ the linear map (6) from $`(x_m)_{|m|\lt n}`$ to $`(A_{n,m})_{|m|\le n}`$ does not increase the Euclidean norm.

*Proof.* Put $u=\sqrt{n+m}$, $v=\sqrt{n-m}$, $`a=\sqrt{n+m-1}\,x_{m-1}`$, $`b=\sqrt{n-m-1}\,x_{m+1}`$, $z=tux_m+qb$ and $w=tvx_m-qa$. The right side of (6) is $vz+uw$. Since $u^2+v^2=2n$,

```math
(vz+uw)^2+(uz-vw)^2=2n(z^2+w^2)=(2n)^2x_m^2+\Phi(ux_m,b)-\Phi(a,vx_m),
```

where $`\Phi(\alpha,\beta)=2nq^2(\beta^2-\alpha^2)+4ntq\,\alpha\beta`$. The term added at order $m$ is $`\Phi\big(\sqrt{n+m}\,x_m,\sqrt{n-m-1}\,x_{m+1}\big)`$, which is the term subtracted at order $m+1$. The two outer terms vanish. Sum over $|m|\le n$ and drop the squares $(uz-vw)^2$. $\square$

So a rounding error made at one degree is never amplified later, and $|A_{n,m}|\le1$.

**Integrals.** For odd $n$ the diagonal is $`U_{n,n}=-\sqrt{(2n-1)!!/(2n)!!}\;B_{n+1}`$ with $`B_k=\int_{\arcsin t}^{\pi/2}\cos^k\theta\,d\theta`$. It follows from $B_0=2\arctan(q/(1+t))$ and $kB_k=(k-1)B_{k-2}-tq^{k-1}$. For $m\lt n$, integrating the derivative of $(1-z^2)P_{n-1}^m(z)$ gives

```math
U_{n,m}=\frac{(2n-1)\,q^2A_{n-1,m}}{(n+1)\sqrt{n^2-m^2}}+\frac{n-2}{n+1}\sqrt{\frac{(n-1)^2-m^2}{n^2-m^2}}\;U_{n-2,m}, \tag{7}
```

without the last term when $m=n-1$. Both factors, of $q^2A_{n-1,m}$ and of $U_{n-2,m}$, lie in $[0,1]$.

**Rounding errors.** The recurrences run in fixed point with unit $2^{-96}$. A product of two fixed-point numbers is computed from high and low halves with an error below 2 units. Stored values have magnitude at most 2. Square roots of rationals are rounded down by integer square roots. The diagonal integrals use outward intervals on a mesh of $2^{-256}$. The errors add up as follows.

| Step | Error bound |
|---|---|
| One component of (6) | at most 32 units |
| One degree of (6), Euclidean norm over at most 4,095 orders | $64\cdot32$ units |
| All degrees through 2,047, by Lemma 9 | $2047\cdot64\cdot32\lt2^{22}$ units |
| One step of (7), beyond the errors carried in | 16 units |
| At most 1,024 steps of (7), starting from error 2 | $2+1024(2^{22}+16)\lt2^{33}$ units |
| After the factor $\sqrt{2n+1}\lt64$ and its rounding | below $2^{40}$ units, that is $2^{-56}$ |
| After rounding to the mesh $1/S$, $S=2^{45}$ | below $0.501/S$ |

In (5) write $`I=\sqrt{2n+1}\,U_{n,m}`$. By Cauchy–Schwarz $|I|\le2$. The cosines and sines are stored with error below $(1+2^{-20})/S$, so each product of a stored $I$ with a stored cosine is within $2.51/S$ of the true one. Products and sums are exact in 128-bit integers. If $`W=\frac1N\sum_{j,l}|d_{j,l}|`$, the average over $j$ is therefore within $2.51\,W/S$. Its truncation adds $1/S$. The average itself is at most one in magnitude, because for each sector $`\int_0^1(2n+1)A_{n,m}^2\,dz=1`$. So the error of the stored sinc factor adds at most $1.1/S$, and the last truncation adds $1/S$. Every real component of (5) is within $\varepsilon/S$ of its stored value, where

```math
\varepsilon=\lceil 3W\rceil+4 .
```

The program computes $W$ for each function.

For stored components $\alpha,\beta$ of $f,g$ in units of $1/S$, with errors $\varepsilon_f,\varepsilon_g$, the exact product differs from $\alpha\beta$ by at most $\varepsilon_g|\alpha|+\varepsilon_f|\beta|+\varepsilon_f\varepsilon_g$, and the exact square of the first is at least $\max(0,|\alpha|-\varepsilon_f)^2$. Adding these over the orders gives the interval for $c_n$ and the lower bound for $e_n$, rounded outward to $2^{-51}$. The programs are [dense/dense.cpp](dense/dense.cpp) for the table of $I$, run with largest degree 2,047, and [cells/cells.cpp](cells/cells.cpp) for (5) and the products.

## 7. The coefficients above degree 2047

For $n\le2047$ every pair has an enclosure of $c_n$, and all pairs are combined before taking $|a_n|$. For $n\gt2047$ the energy that the lower degrees have not used gives a bound. Let $\beta_{n}$ be the certified lower bound on $e_n$ for pair $i$ and $`\varrho_i=1-\sum_{n\le2047}\beta_n`$. By (4),

```math
\sum_{2047\lt n\lt8000}|c_n(f_i,g_i)|\le\sum_{n\gt2047}e_n\le\varrho_i .
```

Put $`C_n=F_n\big|\sum_kq_kP_n(t_k)\big|/\sum_kq_k`$. Then

```math
\sum_{2047\lt n\lt8000}|a_n|\ \le\ \Big(\max_{2047\lt n\lt8000}C_n\Big)\sum_i\frac{w_i}{\sum w}\,\varrho_i . \tag{8}
```

The latitudes were chosen to make $C_n$ small above degree 2,047 while keeping $C_1$ close to one. Here $\max C_n\lt0.000124$ and $1-C_1\lt0.0000022212$.

## 8. The final count

The values $P_n(t_k)$ come from the recurrence $P_{n+1}=\big((2n+1)tP_n-nP_{n-1}\big)/(n+1)$ on a mesh of $10^{-32}$.

**Lemma 10 (Legendre recurrence).** Compute $P_n(t)$, $|t|\le1$, in this way with an error of at most one mesh unit in each new value, including $P_1=t$. Then the error in $P_n$ is at most $n(n+1)/2$ units.

*Proof.* Follow a single error $\delta$ made at degree $k$. It satisfies the exact recurrence with $\epsilon_{k-1}=0$ and $\epsilon_k=\delta$. The quantity

```math
\mathcal E_j=(1-t^2)\epsilon_j^2+(\epsilon_{j-1}-t\epsilon_j)^2=(1-t^2)\epsilon_{j-1}^2+(\epsilon_j-t\epsilon_{j-1})^2
```

does not increase with $j$, because $\epsilon_{j+1}-t\epsilon_j=\frac{j}{j+1}(t\epsilon_j-\epsilon_{j-1})$. It starts at $\delta^2$, so $|\epsilon_j-t\epsilon_{j-1}|\le|\delta|$ and $|\epsilon_n|\le(n-k+1)|\delta|$. Sum over $1\le k\le n$. $\square$

[verify_cells.py](verify_cells.py) reads the stored intervals and weights. It computes the exact fractions $F_n$ by integer convolution and rounds every contribution in the unfavorable direction. In units of $10^{-24}$ it finds the following.

| Quantity | Bound |
|---|---:|
| $a_1$ | at least 691984116372765256466749 |
| $\sum_{3\le n\le2047}\lvert a_n\rvert$ | at most 214100648803761501 |
| $\sum_{2047\lt n\lt8000}\lvert a_n\rvert$ | at most 59606251062656333 |
| **$a_1-\sum_{n\gt1}\lvert a_n\rvert$** | **at least 691983842665865390048915** |

The last line is the first minus the other two, and it is $10^{24}r_0$. The comparison $10^{9}\cdot10^{24}\lt1445120447\cdot10^{24}r_0$ is between integers. This completes the proof of Theorem 1. $\square$

## 9. What checks each step

| Step | Lean | Integer programs |
|---|---|---|
| Spin measurements, relabelling, finite local models, $v_{\rm proj}=1/K_G(3)$ for finite lists | [WernerLocality](N11/WernerLocality.lean), [WernerProjectors](N11/WernerProjectors.lean), [WernerVisibility](N11/WernerVisibility.lean) | |
| Proposition 2 and Lemma 3 | [TangentScore](N11/TangentScore.lean), [LegendreFrame](N11/LegendreFrame.lean), [HarmonicRounding](N11/HarmonicRounding.lean) | |
| Lemmas 4, 5 and 6 | [Circle](N11/Average/Circle.lean), [Character](N11/Average/Character.lean), [Kernel](N11/Average/Kernel.lean) | |
| Theorem 7 | `Mixture.identity` in [Response](N11/Average/Response.lean) | |
| Theorem 8, from finite lists to all directions | `one_model` and `born_model` in [AllDirections](N11/AllDirections.lean) | |
| Cell patterns are measurable, bounded and odd | [Cells/Signs](N11/Cells/Signs.lean) | |
| Theorem 1 at $v=r_0$ for all directions, given the three bounds of Section 8 | `pattern_certificate` in [Cells/Identity](N11/Cells/Identity.lean). Smaller $v$ follow by `projective_threshold` and `born_model` | |
| Lemma 9 and the energy argument of Lemma 10, as separate inequalities | [Stability](N11/Dense/Stability.lean), [HarmonicTail](N11/HarmonicTail.lean) | |
| Formulas (5) to (7) and their rounding errors | not formalized | [rebuild.py](cells/rebuild.py) |
| The relations (4) and the tail bound (8) | not formalized | |
| The three bounds of Section 8 | not formalized | [verify_cells.py](verify_cells.py), [cross_cells.py](cross_cells.py) |

In Lean the coefficient $c_n(f,g)$ is defined as $`(2n+1)\iint f(u)g(w)P_n(u\cdot w)\,d\sigma\,d\sigma`$. The measure $\sigma$ is the image of Haar measure on $O(3)$, and `surface_unique` proves that it is the only rotation-invariant probability measure on the sphere. The Lean proofs use only the axioms `propext`, `Classical.choice` and `Quot.sound`. The proofs of Lemmas 4 to 6 there are elementary and do not use spherical harmonics.

The two scripts for Section 8 use different arithmetic but share the stored projection table. The program for Section 6 rebuilds that table from the patterns. Two further tests of that program are recorded in [cells/verification.txt](cells/verification.txt).

**Replay.** With Python 3.9 or later and no other package:

```sh
python3 -B -m unittest test_cells
python3 -B verify_cells.py
python3 -B cross_cells.py
```

Rebuilding the table needs a C++17 compiler, GMP and about 4.4 GB of temporary space:

```sh
python3 -B cells/rebuild.py
```

The Lean build and audit, after `lake exe cache get`:

```sh
python3 -B audit.py
```

## 10. Limits and credits

**What is left.** A numerical search over all cell patterns suggests that $v_{\rm proj}$ is below about $0.691987$ ([upper/CEILING.md](upper/CEILING.md)). If so, $r_0$ is within about $0.000003$ of the exact value and most of the interval up to $0.6923560$ comes from the upper bound. This is evidence and not a proof, because the search may miss better patterns.

An earlier version of this work reached $0.691981357$ with one reversal per sector and oscillating bands ([wide/README.md](wide/README.md)). Those functions cannot reach $0.69198245$ with any weights and latitudes ([wide/LIMIT.md](wide/LIMIT.md)). The new patterns pass that limit.

The method, the first sector signs and the bound in Lemma 3 are due to Marseille Team Maths [5]. Their data are licensed [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/), and the search for the patterns here started in part from refined versions of them. Pokutta [6] introduced latitudes chosen conditionally on the pair, which the earlier version used. The parts added here to [5] and [6] are the free cell patterns, the computation through degree 2,047, and the Lean proofs of Theorems 7 and 8. No data from [2] or [3] is used, and the proof in [3] was not checked.

The arguments, programs, Lean proofs and text were produced with AI coding assistants under the author's direction. No one outside the project has reviewed the proof.

## References

1. A. Acín, N. Gisin, B. Toner, [Grothendieck's constant and local models for noisy entangled quantum states](https://arxiv.org/abs/quant-ph/0606138), 2006.
2. Correia, [Zenodo record 25418786](https://doi.org/10.5281/zenodo.25418786), December 2026.
3. Prospe Labs, [kg-window-bounds](https://github.com/Prospe-Labs/kg-window-bounds), December 2026.
4. S. Pokutta, [Dyadic rotations](https://lemmata.iol.berlin/grothendieck-lower-bounds/dyadic-rotations).
5. Marseille Team Maths, [Hexagon 2612.01243v1](https://hexagonmath.org/2612.01243v1), December 2026.
6. S. Pokutta, [Profile latitudes](https://lemmata.iol.berlin/grothendieck-lower-bounds/profile-latitudes).
7. [Open Quantum Problems, N11](https://openquantumproblems.com/p/N11).
