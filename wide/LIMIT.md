# A limit on using low first harmonics to cancel errors

The lower bound of [this certificate](README.md) is $0.691981357365093494259608$. The following family has best coefficient margin **strictly below $0.69198245$**.

* Take any of the 177 distinct sector pairs in [the sector data](../dense/signs.json), the [earlier strip](../dense/strip.json), or any of the three band pairs in [law.json](law.json).
* Also allow **any** pair of bounded odd responses on the sphere with degree-one projection product $|c_1|\le0.006$. This includes all 158 alternating pairs in the new mixture.
* Permit arbitrary mixtures, sign flips, exchanges of sides, a separate arbitrary distribution of latitude cosines for each pair, and further isotropic averaging.

The upper limit applies to $`L(a)=a_1-\sum_{n\gt 1}|a_n|`$ for mixtures of those responses. It gives no upper bound on N11. The remaining possible gain in $L$ is less than $0.000001092634906505740392$. This is about $`0.2922\%`$ of the interval at that time to the [conditional upper bound](../upper/README.md). Within the coefficient method, surpassing the limit requires a different pair with $`|c_1|\gt 0.006`$. A rotation of one side relative to the other can change its projection products and thus count as a different pair.

## A single functional for all the mixtures

For odd degrees $n=1,3,\ldots,2047$ let $d_n$ be the signed integers in [functional.json](functional.json) divided by $10^{12}$, and take $d_n=0$ above that range. In the numerical search we minimized the maximum score on an increasing list of trial angles, subject to $d_1=1$ and $|d_n|\le0.69$ for every $`n\gt 1`$. The proof uses the rounded coefficients, with the box constraints checked directly.

For a pair with projection products $c_n$, put

```math
S(t)=\sum_n d_n c_n P_n(t).
```

The [mixture argument](../dense/LIMIT.md#a-finite-test-of-every-mixture) gives $L(a)\le\sum_n d_n a_n\le\sup |S(t)|$, with the supremum over pairs and $-1\le t\le1$. By Cauchy–Schwarz and Parseval, $\sum_n|c_n|\le 1$ for every pair of responses bounded by one. Thus if $|c_1|\le0.006$, every latitude obeys

```math
|S(t)|\le |c_1|+0.69(1-|c_1|)\le0.69186.
```

This uniform estimate covers a whole class even when its higher coefficients are unknown. For a sign with jumps at positive heights $h_j$ in descending order, its first moment against $x$ is $(1-2\sum_{j=0}^{m-1}(-1)^j h_j^2)/2$. The alternating pair has identical signs up to a flip, so $|c_1|$ is three times the square of this moment. The verifier checks the threshold separately for every such pair.

## The other pairs at every latitude

There are 182 finite columns, counting the repeated sector pair twice. The [projection calculation](README.md#sector-projections-through-degree-2047) supplies their outward intervals. For the earlier strip the checker extends the [exact dyadic recurrence](../dense/README.md#adding-an-equatorial-strip) to degree 2,047.

[limit_wide.py](../limit_wide.py) uses the [angular interpolation proof](../dense/LIMIT.md#bounding-the-score-between-endpoints) with an integer Legendre mesh of $10^{-26}$. For clarity, put $c_n\in[\hat c_n-r_n,\hat c_n+r_n]$, $R=\sum |d_n|r_n$ and $K=\sum|d_n\hat c_n|n(n+1)/2$. Over an interval of width $w$ in $x$, use $t=1-x^2$. Its angular width is at most $2w$. If the absolute computed midpoint-polynomial values at its two endpoints are at most $B$, then

```math
|S(t)|\le B+R+K/10^{26}+Kw^2/2 .
```

The last term follows by interpolation in the angle. The checker accepts a column on an interval only if this sum is strictly below the claimed limit. Both children inherit every column that still needs verification. A depth limit causes failure. The resulting 625 intervals, at maximum depth 18, cover $0\le x\le1$. Oddness covers negative cosines. There are finitely many accepted comparisons, and the small-first-coefficient class has a uniform strict bound, so taking the supremum preserves strictness.

From `oqm-n11` run `python3 -B limit_wide.py`. The [verification record](verification.txt) includes the output. The [general Lean lemmas](../N11/Dense/Functional.lean) about interpolation and arbitrary probability mixtures are reused mathematically. The particular bounds and interval algorithm are checked outside Lean.
