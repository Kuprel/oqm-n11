# Determinant series for the projective Werner threshold

The [research note](../output/pdf/N11-visibility-series.pdf) derives a series for the exact threshold of [N11](https://openquantumproblems.com/p/N11) and a second construction of explicit local models and Bell inequalities. No external data or numerical optimization enters the series. The work is local and unreviewed. A convergent representation alone does not establish an independent sharp evaluation of the order-three Grothendieck constant.

The [rational-grid variant](RATIONAL.md) has an end-to-end Lean proof. The formulas below refer to the spherical construction.

For a positive integer $d$ use $k=4d^5$. Sections 10–12 give the rational matrix $H$ and $b_d$ is the positive $2k$-th root of $\det H/\det H^\circ$. With $\gamma_d=d(d+3)/(d^2+3d+3)$ and $a_d=d^2\gamma_d^2 b_d/(d^2+3)$ the results are

```math
\gamma_d^2b_d\le v_{\rm proj}\le (1+d^{-2})b_d,
```

```math
v_{\rm proj}=a_1+\sum_{j\ge0}(a_{2^{j+1}}-a_{2^j}),\qquad 0\le v_{\rm proj}-a_{2^J}\le 10/4^J.
```

Only the first two dyadic terms have been calculated. The matrix for $d=4$ has 11,470,030,849 rows. For useful numerical bounds see the independent [harmonic certificate](../NOTE.md). None of these values is a threshold for general POVMs.

## Run the checks

From this directory, Python 3.9 or later suffices for the following commands.

```sh
python3 -B -m unittest -v test_series
python3 -B moments.py
python3 -B witness.py
```

- [moments.py](moments.py) implements the rational rules directly, including the trace in the Legendre polynomial quotient, the sum over even set partitions, the mixture law and the determinant. The examples use $(d,k)=(1,4),(2,1),(2,2)$. The two smaller orders for $d=2$ are only test cases.
- [witness.py](witness.py) isolates the unique real stationary point for the polynomial of degree 72 on page 9 at $d=2$ by bisection with integer comparisons. The tangent and function value at the left endpoint enclose the minimum. It reports floors in units of $10^{-36}$. Its $T$ differs from $b_2$.
- [test_series.py](test_series.py) cross-checks the first determinant by all 256 sign pairs, compares the two independent moment rules through total degree four, and checks the degree-72 example. For the full second determinant it checks the saved data digest, the ratio by dense Gaussian elimination modulo three primes, and the reported root by exact integer inequalities. The modular checks detect errors but do not prove the exact fraction on their own.

## Rebuild the second determinant exactly

The full computation uses GMP and C++17. On a Mac with Homebrew, run

```sh
work="$(mktemp -d)"
gmp_prefix="$(brew --prefix gmp)"
clang++ -O3 -std=c++17 -isystem "$gmp_prefix/include" -L"$gmp_prefix/lib" hankel.cpp -lgmpxx -lgmp -o "$work/hankel"
python3 -B directions.py > "$work/table.txt"
"$work/hankel" 128 < "$work/table.txt" > "$work/d2.txt"
gzip -dc d2.txt.gz | cmp - "$work/d2.txt"
shasum -a 256 "$work/d2.txt"
```

On Linux with GMP in the compiler search path the compile command is `g++ -O3 -std=c++17 hankel.cpp -lgmpxx -lgmp -o "$work/hankel"`. The expected SHA-256 of the decompressed data is `dccf6c5f26ae35994e9e750cae195453173094163e13b02d2ee4069a11c29b5a`. For the small checks use orders 1 and 2 and compare the final fractions with the output of [moments.py](moments.py).

[Directions](directions.py) uses nine pairs of antipodal points. The two coordinates lie in $\mathbb Q(\sqrt{10})$. Pinning one sign on each side preserves all even total moments, and all odd total moments of the full law vanish. At even order $n=2k$, write $f_r(t)=\mathbb E(X_1+tX_3)^r$. For $U$ uniform on the circle the two-copy formula becomes

```math
\mathbb E(Z_1+tZ_3)^n=4^{-n}\sum_{r=0,2,\ldots,n}\binom{2r}{r}\binom{2n-2r}{n-r} f_r(t)f_{n-r}(t).
```

[The evaluator](hankel.cpp) divides each coefficient by $\binom{n}{j}$ to get $\mathbb E Z_1^{n-j}Z_3^j$. It outputs a common denominator and 257 integer numerators, followed by the reduced ratio of determinants. The Hankel minors satisfy the Desnanot–Jacobi identity. All divisions in that recurrence are checked for exactness. The resulting floor of $10^{36} b_2$ is `710622998687744488184377076226976859`.

## Scope of the formal proof

[VisibilitySeries.lean](../N11/VisibilitySeries.lean) proves the determinant minimization for an arbitrary positive definite real matrix, the size estimate on the loss factor, and the resulting enclosure under the geometric hypotheses. It also proves monotonicity, convergence, and the error bound from the dyadic enclosures. The spherical and probabilistic arguments giving the hypotheses, the rational coefficient rules and the paired construction on page 9 are outside this Lean proof.

Run the [axiom audit](../checks/CheckVisibilitySeries.lean) from this directory after fetching the Mathlib cache in the N11 root.

```sh
cd ..
lake build N11.MomentVisibility
lake env lean checks/CheckVisibilitySeries.lean
```

To rebuild the PDF from [Visibility.tex](Visibility.tex), run `uv run --script render.py` from this series directory with Tectonic installed.
