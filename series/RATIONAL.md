# A rational determinant series checked in Lean

This local construction gives the projective Werner threshold as a convergent series. It uses a Cartesian grid in the ball and power sums of Bell scores. Its coefficients differ from the spherical construction in the [research note](../output/pdf/N11-visibility-series.pdf). Both constructions use the same scalar estimate. The grid matrices are too large to give a practical sharp evaluation of N11.

## Construction

For an integer $d\ge 1$ take $N=24d^2$ and $m=(2N+1)^3$. Enumerate the cubic grid $`\{-1,-1+1/N,\ldots,1\}^3`$. Replace every point outside the closed unit ball by zero and keep its index. Write $G$ for the Gram matrix of these $m$ vectors.

Let $W$ run over all $m\times m$ tables whose entries lie in $[-1,1]\cap (Nm^2)^{-1}\mathbb Z$. Set $F_W(X)=\sum_{ij}W_{ij}X_{ij}$ and $k=d^2[2m+(2Nm^2+1)m^2+1]$. Define

```math
D_W=1+\sum_{s,t\in\{\pm1\}^m} F_W(st^T)^{2k},\qquad q_W=F_W(G)^k.
```

The [determinant identities](../N11/BellMoments.lean) give positive determinants for

```math
H=\begin{pmatrix}1&q^T\\q&\operatorname{diag}(D)+qq^T\end{pmatrix},\qquad H^\circ=\operatorname{diag}(D)+qq^T.
```

The quotient $\det H/\det H^\circ=(1+\sum_W q_W^2/D_W)^{-1}$ is rational. Let $b_d$ be its positive $2k$-th root. Every table enters the sum, so no optimization or external certificate is needed.

## Proof and scope

The [power bounds](../N11/BellMomentBounds.lean) compare the power sums with the largest deterministic score and use a rounded separating functional for the converse bound. The [visibility proof](../N11/MomentVisibility.lean) combines them with the grid error and the [physical projective-measurement reduction](../N11/WernerVisibility.lean). With $\gamma_d=d(d+3)/(d^2+3d+3)$ it proves

```math
\gamma_d^2 b_d\le v_*\le(1+d^{-2})b_d.
```

Writing $a_d=d^2\gamma_d^2b_d/(d^2+3)$ gives

```math
v_*=a_1+\sum_{j\ge0}(a_{2^{j+1}}-a_{2^j}),\qquad 0\le v_*-a_{2^J}\le10\,4^{-J}.
```

Each increment is strictly positive. The proof includes locality at the endpoint and an upper bound for POVM visibility. The independent numerical certificate and the spherical quadrature estimates remain outside this proof.

Run the local audit from the N11 repository root after fetching the Mathlib cache.

```sh
lake build N11.MomentVisibility
lake env lean checks/CheckVisibilitySeries.lean
```
