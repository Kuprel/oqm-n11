# A local model for the two-qubit Werner state at visibility 0.691981357

Brett Kuprel, 22 December 2026

**Abstract.** We prove that the two-qubit Werner state with singlet weight at most $0.691981357365093494259608$ is Bell local for all projective measurements, so $K_G(3)\lt 1.445125638$. The proof is computer-assisted. Pairs of sign functions on the sphere are averaged over random rotations, and the resulting correlation is a finite Legendre sum whose coefficients are bounded with integer arithmetic. This paper contains the whole argument, including the step from finite lists of directions to all directions at once. The analytic part for finite lists is checked in Lean. The numerical bounds on the coefficients are checked by integer programs.

## 1. Result

Let $`\rho_v=v\,|\psi^-\rangle\langle\psi^-|+(1-v)I/4`$ with $0\le v\le1$. Two parties each hold one qubit of a single copy. Measuring spin along unit vectors $x,y\in S^2$ gives outcomes $a,b=\pm1$ with probability

```math
p(a,b\mid x,y)=\tfrac14\left(1-ab\,v\,x\cdot y\right). \tag{1}
```

The state is *projectively local* if one probability space carries random signs $A_x,B_y$, for all $x,y\in S^2$, whose joint law for each pair $(x,y)$ is (1). Let $v_{\rm proj}$ be the supremum of the $v$ for which this holds. Every projective measurement on a qubit is a relabelling of a spin measurement or has a constant outcome, so nothing is lost by using spin measurements.

Put

```math
r_0=\frac{691981357365093494259608}{10^{24}} .
```

**Theorem 1.** The state $\rho_v$ is projectively local for every $0\le v\le r_0$. Hence $v_{\rm proj}\ge r_0$ and $K_G(3)\le 1/r_0\lt 1.445125638$.

Here $K_G(3)$ is the least $K$ with $`F\big((x_i\cdot y_j)_{ij}\big)\le K\max_{\alpha,\beta}F(\alpha\beta^T)`$ for all finite lists of unit vectors in $\mathbb R^3$, all real linear functionals $F$ on tables and all sign vectors $\alpha,\beta$. Acín, Gisin and Toner [1] showed $v_{\rm proj}=1/K_G(3)$. Theorem 1 needs only the easy direction, given at the end of Section 4.

The previous published lower bounds are $0.69197438$ (Correia [2]) and $0.69197693$, from $K_G(3)\le1.44513487$ (Prospe Labs [3]). The best published upper bound is $0.6923560$ (Pokutta [4]). The exact value is open. Nothing here concerns general measurements.

**Outline.** Section 2 turns a local Legendre sum into a visibility. Section 3 builds such a sum from pairs of functions on the sphere. Section 4 passes to all directions. Sections 5 to 8 give the functions and bound the coefficients. Section 9 adds up the bounds and Section 10 says what checks each step.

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

*Proof of Theorem 1 from the estimates below.* Sections 5 to 9 give data for which (3) has only odd terms and $a_1-\sum_{n\gt1}|a_n|\ge r_0$. Theorem 7 and Proposition 2 make $`r\,x_i\cdot y_j`$ local for $`r=a_1-\sum_{n>1}|a_n|`$, hence for $r_0$ as well, since $0\in\mathcal C$. Theorem 8 and the two remarks finish the proof. $\square$

## 5. The sign functions and the mixture

All functions below take values $\pm1$ off a null set and are odd, $f(-x)=-f(x)$. Then $c_n=0$ for even $n$. Write

```math
e_n=\tfrac12\left(\|\Pi_nf\|^2+\|\Pi_ng\|^2\right),\qquad |c_n(f,g)|\le e_n,\qquad \sum_{n\ \mathrm{odd}}e_n=1 . \tag{4}
```

The inequality is Cauchy–Schwarz and the sum is Parseval's identity.

**Sector signs.** Divide longitude into $N=2048$ equal sectors centered at $2\pi j/N$. A function is given by integers $|k_j|\lt512$ for $0\le j\lt1024$, continued by $k_{j+1024}=-k_j$. In sector $j$ it is $+1$ where the height $z$ exceeds $h_j=k_j/512$ and $-1$ below. There are 178 pairs in [dense/signs.json](dense/signs.json), of which 156 are used.

**Band signs.** These depend on $z$ alone. Given heights $1\gt h_0\gt\dots\gt h_{m-1}\gt0$, in units of $2^{-22}$, start with $+1$ at the north pole, reverse at each height, and continue oddly to $z\lt0$. Three pairs of band signs have one or two heights on each side. Another 158 pairs have the form $(f,\pm f)$, where $f$ has between 25 and 491 heights. We call these 158 pairs *waves* and the other 159 pairs *ordinary*. The wave heights were chosen near zeros of Legendre polynomials so that each pair cancels one unwanted higher coefficient. The proof uses only the stored integers.

**Weights.** [wide/law.json](wide/law.json) lists 84 latitude cosines and integer weights. The ordinary pairs have 1,933 positive weights, with sum $999999587027299351$. One of these pairs has weight zero. The waves all have latitude cosine $1$ and weights with sum $412972700672$. Every weight is divided by the total $1000000000000000023$ to give $p_{ij}$.

**Filter.** Take $M=4000$ and, with $D=8003$, $s=2k+1$ and $u=s(D-s)$,

```math
b_k=u\,(2D^2+3u),\qquad 0\le k\le4000 .
```

Since $F_n$ vanishes for $n\gt8000$ and even degrees drop out, only the 4,000 odd degrees from 1 to 7,999 occur in (3). They split as

```math
a_n=a_n^{\rm ord}+a_n^{\rm wave}
```

into the contributions of the two groups of pairs.

## 6. Projections of sector signs through degree 2047

This section encloses $c_n$ and bounds $e_n$ from below for odd $n\le2047$. The results are stored as integers in units of $2^{-51}$ in [dense/coefficients.txt](dense/coefficients.txt) and [wide/coefficients.txt](wide/coefficients.txt).

**Fourier form.** Let $P_n^m$ be the associated Legendre functions with the Condon–Shortley sign, $`A_{n,m}=\sqrt{(n-m)!/(n+m)!}\,P_n^m`$ for $0\le m\le n$, and $`U_{n,m}(t)=\int_t^1A_{n,m}(z)\,dz`$. Integrating $2\cdot\mathbf 1_{z\gt h_j}-1$ over the sectors against the normalized harmonics gives the coefficient of a sector sign at order $m\ge0$,

```math
\frac{\mathrm{sinc}(m\pi/N)}N\sum_{j=0}^{N-1}\sqrt{2n+1}\,U_{n,m}(h_j)\,e^{-2\pi\mathrm i\,mj/N},\qquad \mathrm{sinc}u=\frac{\sin u}{u}. \tag{5}
```

For two signs, multiply real parts and imaginary parts, add, and count orders $m\gt0$ twice. This gives $c_n$. The squared norms give $e_n$. For odd $n$ and $t\gt0$, parity gives $U_{n,m}(-t)=U_{n,m}(t)$ for even $m$ and $2U_{n,m}(0)-U_{n,m}(t)$ for odd $m$, so nonnegative heights suffice.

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
| After the reflection rule for negative heights | below $2/S$ |

In (5) write $`I=\sqrt{2n+1}\,U_{n,m}`$. By Cauchy–Schwarz $|I|\le2$, and the cosines, sines and sinc factors are stored with error at most $2/S$. Each summand then has error at most $(6+4/S)/S$. The average over $j$ inherits this bound. Its truncation adds $1/S$, the product with the sinc factor adds at most $2(2+8/S)/S$, and the last truncation adds $1/S$. Every real component of (5) is therefore within $16/S$ of its stored value.

For stored components $\alpha,\beta$ in units of $1/S$, the exact product differs from $\alpha\beta$ by at most $16(|\alpha|+|\beta|+16)$, and the exact square of the first is at least $\max(0,|\alpha|-16)^2$. Adding these over the orders gives the interval for $c_n$ and the lower bound for $e_n$, rounded outward to $2^{-51}$. All intermediate integers are shown or checked to fit in 128 bits ([dense/dense.cpp](dense/dense.cpp), [wide/rebuild.py](wide/rebuild.py)).

## 7. Projections of band signs through degree 7999

A band sign has only the zonal coefficient $A_n/\sqrt{2n+1}$ in degree $n$. With

```math
W_n(h)=(2n+1)\int_h^1P_n(z)\,dz=P_{n-1}(h)-P_{n+1}(h)=\frac{2n+1}{n+1}\left(P_{n-1}(h)-hP_n(h)\right), \tag{8}
```

integration over the bands gives, for odd $n$,

```math
A_n=(-1)^mW_n(0)+2\sum_{j=0}^{m-1}(-1)^jW_n(h_j). \tag{9}
```

For two band signs $c_n=A_nB_n/(2n+1)$ and $e_n=(A_n^2+B_n^2)/(2(2n+1))$.

**Lemma 10 (Legendre recurrence).** Compute $P_n(t)$, $|t|\le1$, from $P_{n+1}=\big((2n+1)tP_n-nP_{n-1}\big)/(n+1)$ with an error of at most one mesh unit in each new value, including $P_1=t$. Then the error in $P_n$ is at most $n(n+1)/2$ units.

*Proof.* Follow a single error $\delta$ made at degree $k$. It satisfies the exact recurrence with $\epsilon_{k-1}=0$ and $\epsilon_k=\delta$. The quantity

```math
\mathcal E_j=(1-t^2)\epsilon_j^2+(\epsilon_{j-1}-t\epsilon_j)^2=(1-t^2)\epsilon_{j-1}^2+(\epsilon_j-t\epsilon_{j-1})^2
```

does not increase with $j$, because $\epsilon_{j+1}-t\epsilon_j=\frac{j}{j+1}(t\epsilon_j-\epsilon_{j-1})$. It starts at $\delta^2$, so $|\epsilon_j-t\epsilon_{j-1}|\le|\delta|$ and $|\epsilon_n|\le(n-k+1)|\delta|$. Sum over $1\le k\le n$. $\square$

The program [wide/zones.cpp](wide/zones.cpp) evaluates (9) twice for each of the 164 lists of heights and all odd $n\le7999$. The first evaluation uses $P_{n-1}-P_{n+1}$ in (8), mesh $2^{-86}$ and truncation. The second uses the last form in (8), mesh $2^{-85}$ and rounding to nearest. Put $E=8000\cdot8001/2$. In the first, Lemma 10 for $P_{n-1}$ and $P_{n+1}$ gives $W_n$ an error of at most $2E$ mesh units. In the second, each rounding error is at most half a unit, so Lemma 10 bounds the error of $P_n$ by $n(n+1)/4$. The error of $W_n$ is then at most $2\left(\tfrac{(n-1)n}4+\tfrac{n(n+1)}4\right)=n^2\le2E$, plus one unit for the final division. The absolute sum of the multipliers in (9) is at most $1+2\cdot512=1025$. After conversion to units of $2^{-52}$ the errors are at most

```math
1+\frac{1025\cdot2E}{2^{34}}\lt5\qquad\text{and}\qquad1+\frac{1025(2E+1)}{2^{33}}\lt9 .
```

The program checks that the two results differ by at most 14 units. [wide/zones.py](wide/zones.py) uses the smallest interval containing both enclosures. For the waves it adds the signed intervals of $\pm A_n^2/(2n+1)$ with their weights, before any absolute value is taken.

## 8. The coefficients above degree 2047

For $n\le2047$ every pair has an enclosure of $c_n$, and all pairs are combined before taking $|a_n|$. For $n\gt2047$ we use $|a_n|\le|a_n^{\rm ord}|+|a_n^{\rm wave}|$. The wave part is enclosed directly by Section 7. The ordinary part is bounded by the energy that the lower degrees have not used.

Fix an ordinary pair $i$. Let $\beta_n$ be the certified lower bound on $e_n$ for $n\le2047$, zero for larger $n$, and let $\varrho=1-\sum_n\beta_n$. Let $C_n$ be an upper bound on $F_n\big|\sum_jp_{ij}P_n(t_j)\big|$ for odd $2047\lt n\lt8000$ and zero otherwise. By (4) the pair contributes at most

```math
\sum_nC_n|c_n|\ \le\ \sum_n(e_n-\beta_n)C_n\ \le\ \varrho\max_nC_n . \tag{10}
```

**A constraint from three signs.** Any three signs satisfy $1-\alpha\beta-\beta\gamma+\alpha\gamma\ge0$. Take the values of one sign function $f$ at three successive points on a great circle with spacing $\arccos t$, and apply a uniform rotation. The mean of $f(x)f(y)$ at $x\cdot y=t$ is $`\sum_n\|\Pi_nf\|^2P_n(t)`$. This is Lemma 6 with $g=f$ summed over $n$, which is allowed because $\sum_n\Pi_nf=f$ in $L^2(\sigma)$. Average the result for $f$ and $g$:

```math
\sum_{n\ \mathrm{odd}}e_nD_n(t)\ge0,\qquad D_n(t)=1-2P_n(t)+P_n(2t^2-1). \tag{11}
```

**Lemma 11.** Let $\lambda_k\ge0$ and $t_k\in[-1,1]$, let $Z_n\ge\sum_k\lambda_kD_n(t_k)$, and let $\Theta\ge C_n+Z_n$ for **every** odd $n\ge1$. Then

```math
\sum_n(e_n-\beta_n)C_n\ \le\ \varrho\,\Theta+\sum_n\beta_nZ_n .
```

*Proof.* By (11) $\sum_ne_nZ_n\ge0$. Add it to the left side and write $e_n=(e_n-\beta_n)+\beta_n$. The first part gives at most $`\sum_n(e_n-\beta_n)\Theta=\varrho\,\Theta`$. $\square$

For each pair the program uses one or two values $t_k$ from [wide/prices.json](wide/prices.json) and takes the better of (10) and Lemma 11. How those values were found does not matter for the proof.

**Degrees above 7999.** Lemma 11 needs a bound on $D_n$ for infinitely many $n$, where $C_n=0$. The argument of Lemma 10 applied to $P_n$ itself shows that $(1-t^2)P_n^2+(P_{n-1}-tP_n)^2$ does not increase with $n$. With $\nu=7999$ and $0\lt t\lt1$ this gives, for all $n\ge\nu$,

```math
|P_n(t)|\le H(t)=\min\left(1,\sqrt{\frac{(1-t^2)P_\nu(t)^2+(P_{\nu-1}(t)-tP_\nu(t))^2}{1-t^2}}\right),
```

so $D_n(t)\le1+2H(t)+H(2t^2-1)$. The values $t_k$ used here have $2t_k^2-1\gt0$.

## 9. The final count

[verify_wide.py](verify_wide.py) reads the stored intervals and weights. It computes the exact fractions $F_n$ by integer convolution, evaluates $P_n(t_j)$ on a mesh of $10^{-32}$ with the error of Lemma 10, and rounds every contribution in the unfavorable direction. In units of $10^{-24}$ it finds the following.

| Quantity | Bound |
|---|---:|
| $a_1$ | at least 691982744177232773758566 |
| $\sum_{3\le n\le2047}\lvert a_n\rvert$ | at most 1330707253466806737 |
| $\sum_{2047\lt n\lt8000}\lvert a_n^{\rm ord}\rvert$ | at most 43349225854936278 |
| $\sum_{2047\lt n\lt8000}\lvert a_n^{\rm wave}\rvert$ | at most 12755659957755943 |
| **$a_1-\sum_{n\gt1}\lvert a_n\rvert$** | **at least 691981357365093494259608** |

The last line is the first minus the other three, and it is $10^{24}r_0$. The comparison $10^{9}\cdot10^{24}\lt1445125638\cdot10^{24}r_0$ is between integers. This completes the proof of Theorem 1. $\square$

With $\varrho\max C_n$ in place of Lemma 11 the bound is $0.691981352701184770152282$. Without the waves, and with the weights called `baseline` in the same file, it is $0.691981348868062473544329$. Both exceed the earlier bounds in Section 1.

## 10. What checks each step

| Step | Lean | Integer programs |
|---|---|---|
| Spin measurements, relabelling, finite local models, $v_{\rm proj}=1/K_G(3)$ for finite lists | [WernerLocality](N11/WernerLocality.lean), [WernerProjectors](N11/WernerProjectors.lean), [WernerVisibility](N11/WernerVisibility.lean) | |
| Proposition 2 and Lemma 3 | [TangentScore](N11/TangentScore.lean), [LegendreFrame](N11/LegendreFrame.lean), [HarmonicRounding](N11/HarmonicRounding.lean) | |
| Lemmas 4, 5 and 6 | [Circle](N11/Average/Circle.lean), [Character](N11/Average/Character.lean), [Kernel](N11/Average/Kernel.lean) | |
| Theorem 7 | `Mixture.identity` in [Response](N11/Average/Response.lean) | |
| Sector and band signs are measurable, bounded and odd | [Signs](N11/Average/Signs.lean) | |
| Finite lists at $r_0$, given the four bounds of Section 9 | `wide_certificate` and `sign_certificate` in [Wide/Identity](N11/Wide/Identity.lean) | |
| Theorem 8, from finite lists to all directions | not formalized | |
| Lemma 9, Lemma 11 and the decay used above degree 7999, as separate inequalities | [Stability](N11/Dense/Stability.lean), [HarmonicTail](N11/HarmonicTail.lean), [Envelope](N11/Dense/Envelope.lean) | |
| Formulas (5) to (9) and their rounding errors | not formalized | [rebuild.py](wide/rebuild.py), [zones.py](wide/zones.py) |
| The four bounds of Section 9 | not formalized | [verify_wide.py](verify_wide.py), [cross_wide.py](cross_wide.py) |

In Lean the coefficient $c_n(f,g)$ is defined as $`(2n+1)\iint f(u)g(w)P_n(u\cdot w)\,d\sigma\,d\sigma`$. The measure $\sigma$ is the image of Haar measure on $O(3)$, and `surface_unique` proves that it is the only rotation-invariant probability measure on the sphere. The Lean proofs use only the axioms `propext`, `Classical.choice` and `Quot.sound`. The proofs of Lemmas 4 to 6 there are elementary and do not use spherical harmonics.

The two scripts for Section 9 use different arithmetic but share the stored projection table and the values in `prices.json`. The programs for Sections 6 and 7 rebuild that table from the integers defining the sign functions.

**Replay.** With Python 3.9 or later and no other package:

```sh
python3 -B -m unittest test_verify test_response test_dense test_wide
python3 -B verify_wide.py
python3 -B cross_wide.py
```

Rebuilding the tables needs a C++17 compiler, GMP and about 4.4 GB of temporary space:

```sh
python3 -B wide/zones.py
python3 -B wide/rebuild.py
```

The Lean build and audit, after `lake exe cache get`:

```sh
python3 -B audit.py
```

## 11. Limits and credits

For the sign functions used here, no choice of weights and latitudes in (3) gives a margin of $0.69198245$ or more. This remains true if any pairs with $|c_1|\le0.006$ are added ([wide/LIMIT.md](wide/LIMIT.md)). A clear improvement needs new sign functions. This limits the method and is not an upper bound on $v_{\rm proj}$.

The method, the first sector signs and the bound in Lemma 3 are due to Marseille Team Maths [5]. Their data are licensed [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/), and the sector signs here are modified and refined from them. Choosing the latitude conditionally on the pair is due to Pokutta [6]. New here are the finer sector signs, the computation through degree 2,047, the joint weights, the waves, and Lemma 11 with its extension to all higher degrees. No data from [2] or [3] is used, and the proof in [3] was not checked.

The arguments, programs, Lean proofs and text were produced with AI coding assistants under the author's direction. No one outside the project has reviewed the proof.

## References

1. A. Acín, N. Gisin, B. Toner, [Grothendieck's constant and local models for noisy entangled quantum states](https://arxiv.org/abs/quant-ph/0606138), 2006.
2. Correia, [Zenodo record 25418786](https://doi.org/10.5281/zenodo.25418786), December 2026.
3. Prospe Labs, [kg-window-bounds](https://github.com/Prospe-Labs/kg-window-bounds), December 2026.
4. S. Pokutta, [Dyadic rotations](https://lemmata.iol.berlin/grothendieck-lower-bounds/dyadic-rotations).
5. Marseille Team Maths, [Hexagon 2612.01243v1](https://hexagonmath.org/2612.01243v1), December 2026.
6. S. Pokutta, [Profile latitudes](https://lemmata.iol.berlin/grothendieck-lower-bounds/profile-latitudes).
7. [Open Quantum Problems, N11](https://openquantumproblems.com/p/N11).
