# A stronger local model for the noisy singlet

A [later certificate with free sign patterns](../cells/README.md) improves this bound. This page is kept as the record of the earlier one.

This computer-assisted calculation for [N11](https://openquantumproblems.com/p/N11) gives

```math
\boxed{v_{\rm proj}\ge0.691981357365093494259608},\qquad
 \boxed{K_G(3)<1.445125638}.
```

It improves the [earlier lower bound](../dense/README.md) by $0.000002968604548371763417$. The experiment allows arbitrary finite families of single-copy projective measurements on the two-qubit Werner state. The calculation does not determine the exact threshold or improve the bound for general POVMs. The lower bound is independent of the separate [upper-bound argument](../upper/README.md).

## What is new and what is not

The method is due to [Marseille Team Maths](https://hexagonmath.org/2612.01243v1). That includes the harmonic construction, the central rotation filter, the formula for the sector coefficients, the bound of the tail by the remaining energy, and the inequality that bounds each harmonic score at a maximum (their §11.1). The sector signs in [signs.json](../dense/signs.json) were found by a search that started from their profiles, which are licensed [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). They have been modified and refined. Choosing the latitude conditionally on the sign pair is due to [Sebastian Pokutta](https://lemmata.iol.berlin/grothendieck-lower-bounds/profile-latitudes).

New here are the refined signs, the joint law, the pairs with many latitude bands, the recurrence that raises the degree with its error bound, and the correction to the tail from an inequality on three signs.

Two earlier bounds are close. Prospe Labs gives $K_G(3)\le1.4451349$, so $v_{\rm proj}\ge0.69197693$ ([2 December 2026](https://github.com/Prospe-Labs/kg-window-bounds)). Tomás Correia gives $`v_{\rm proj}\gt 0.69197438`$ ([19 December 2026](https://doi.org/10.5281/zenodo.25418786)). No data from either is used.

## How the construction works

The main improvement comes from resolving twice as many spherical harmonic degrees for the same sector signs and choosing new latitude distributions. That calculation also permits three more sign pairs with a narrow band flipped on each side. The second step adds pairs with many latitude bands whose positions target individual higher harmonics. Each such pair can have very little correlation in degree one and still be useful by canceling an unwanted higher coefficient. A [separate upper estimate on this method](LIMIT.md) limits how much further that strategy can go.

Use probability surface measure. For sign pair $i$ let $c_{in}$ be the inner product of its degree-$`n`$ spherical projections and $e_{in}$ the average of their squared norms. For odd signs only odd degrees occur, $|c_{in}|\le e_{in}$, and $\sum_n e_{in}=1$. Use the [same central rotation](../response/README.md#the-polynomial-and-the-locality-test) as before. For joint probabilities $p_{ij}$ and latitude cosines $t_j$ its local correlation polynomial has coefficients

```math
a_n=F_n\sum_i c_{in}\sum_jp_{ij}P_n(t_j),\qquad n=1,3,\ldots,7999.
```

The [finite Bell argument](../response/README.md#a-finite-proof-of-the-harmonic-score-bound) gives locality through $`a_1-\sum_{n\gt 1}|a_n|`$. Here $c_{in}$ is $2n+1$ times the double integral of $f_i(u)g_i(w)P_n(u\cdot w)$. The argument works by duality for every finite family of measurements, and does not write down one model for all directions. In particular the [projective reduction](https://arxiv.org/abs/quant-ph/0606138) applies at the lower endpoint. The numerical search selected trial weights using linear programs that traded the degree-one coefficient against the absolute residuals and the remaining energy costs. Only the rounded data enter verification.

### Reading the mixture

[law.json](law.json) contains 84 latitude cosines, given by `points` divided by `scale`. The first 156 rows select zero-based `ids` from the [earlier sector data](../dense/signs.json). They include two entries with the same signs but different latitude laws. Three more rows correspond, in order, to `bands`. Each side of a band pair is described by a list of positive heights in descending order. Divide heights by $2^{22}$.

| Model | How to get the joint probabilities | Total integer mass |
|---|---|---:|
| Without the alternating group | Use `baseline` alone | 999999999999999865 |
| With the alternating group | Combine `rows` and `waves` | 1000000000000000023 |

Divide every weight by the actual total for its model. The final ordinary table has 1,933 positive entries and one zero row. Each of the 158 `waves` records contains a sign $s$, a positive weight and the heights of a single response $f$. It denotes the pair $(f,sf)$ at latitude cosine one. Their total weight is 412972700672. The central rotation applies to all components. These signs use 25 to 491 jumps on the positive half of the sphere. The heights were chosen near the zeros of odd Legendre polynomials, then rounded to the fixed grid. The proof works for the supplied integers without any root approximation assumption.

## Sector projections through degree 2047

[rebuild.py](rebuild.py) generates the source for the longer table by replacing `K=1023` with `K=2047` in [dense.cpp](../dense/dense.cpp). It verifies the generated source digest. The first 512 odd rows match the [previous projections](../dense/coefficients.txt) byte for byte. [coefficients.txt](coefficients.txt) here contains just the next 512 rows, through degree 2,047. Every row has a degree and 178 triples of lower product, upper product and lower energy in units of $2^{-51}$.

The [stable recurrence and its error proof](../dense/README.md#computing-the-projections-by-a-stable-recurrence) apply with the following enlarged budgets. The polar mesh is $1/Q=2^{-96}$. There are at most 4,095 signed orders. The one-step error in Euclidean norm is at most $64\cdot32/Q$ by the per-entry estimate. The degree map is a contraction, so the accumulated error is less than $2^{22}/Q$ because $`2047\cdot64\cdot32\lt 2^{22}`$. There are at most 1,024 integral updates and $`2+1024(2^{22}+16)\lt 2^{33}`$. After multiplication by $`\sqrt{2n+1}\lt 64`$ the total error including the scale and product rounding is below $2^{40}/Q$. This keeps the recurrence entries in the range used by the inductive estimates. Conversion to $2^{-45}$ units therefore has error below $0.501$ before reflecting the heights. The original component bound of 16 such units still applies.

The wider cutoff allows every order $`0\le m\lt 2048`$. The sinc factor is nonnegative over this whole range. The largest scaled polar factor is below $64Q$ and the same split products fit signed 128-bit arithmetic. With checked component magnitudes at most $3\cdot2^{45}$ and fewer than 8,192 contributions counted with multiplicity, the final product, interval and energy accumulators are all below $2^{110}$ in magnitude. The binary grid offsets require a 64-bit file position.

## Signs with several latitude bands

For descending positive heights $h_0,\ldots,h_{m-1}$ start with sign $+1$ at the north pole, reverse at each height, then extend oddly to negative height. Boundary assignments have zero area. All nonzero coefficients are zonal. Write

```math
W_n(h)=(2n+1)\int_h^1P_n(u)\,du
 =P_{n-1}(h)-P_{n+1}(h)
 =\frac{2n+1}{n+1}\left(P_{n-1}(h)-hP_n(h)\right).
```

These identities follow by integrating the Legendre derivative identity and using Bonnet's recurrence. Summing the integrals over the alternating bands gives the degree-$`n`$ amplitude $A_n/\sqrt{2n+1}$ where

```math
A_n=(-1)^m W_n(0)+2\sum_{j=0}^{m-1}(-1)^jW_n(h_j).
```

For two amplitudes the product is $A_n B_n/(2n+1)$ and the energy is $(A_n^2+B_n^2)/(2(2n+1))$. In the alternating group the product reduces to $s A_n^2/(2n+1)$.

[zones.cpp](zones.cpp) compares two evaluations of $A_n$ for all 164 height lists at all 4,000 odd degrees. The first computes the Legendre difference by truncating each step toward zero on a $2^{-86}$ mesh. The second uses the last identity with steps rounded to nearest on a $2^{-85}$ mesh. Heights are exact on both grids. The [recurrence error estimate](../dense/README.md#controlling-degrees-above-7999) bounds an individual polynomial error by $E=8000\cdot8001/2$ mesh units in the first calculation and $E/2$ in the second.

Each $W_n$ costs at most $2E$ units on the first grid and $2E+1$ on the second, including the final integer division. There are at most 512 jumps, so the absolute sum of the multipliers in $A_n$ is at most 1,025. Conversion toward zero to $2^{-52}$ units gives absolute errors bounded by

```math
1+1025\cdot2E/2^{34}<5,\qquad
 1+1025(2E+1)/2^{33}<9 .
```

The program checks that the integer results differ by at most 14. The absolute stored Legendre values are at most twice their mesh denominator. In the first recurrence the numerator has magnitude below $`2\cdot 2^{86}\cdot 2^{22}(3\cdot8000+1)\lt 2^{124}`$. The second recurrence, its rounding shift and its derivative expression fit within the same signed 128-bit range. The sum of the weighted $W_n$ terms stays below $2^{101}$. Before conversion to 64-bit words the code checks that both outputs have magnitude at most $128\cdot2^{52}$.

[zones.py](zones.py) takes the hull of the two intervals, computes outward products and squares, and checks [zones.json](zones.json). The three band pairs are kept separate. For the alternating group, sum the squared intervals with their signed integer weights **before** taking an absolute value. Divide by the total group weight to obtain one interval column at every degree. This regrouping is exact because all these pairs have the same latitude. The checker then multiplies by their shared total mass once.

## Residuals and final comparison

Through degree 2,047, combine the product intervals across all pairs and latitudes before bounding the absolute residuals. For higher degrees, apply the triangle inequality between the ordinary and alternating groups. For the ordinary part use either the plain remaining-energy estimate or the [three-sign correction](../dense/README.md#combining-three-sign-constraints-per-component), with [prices.json](prices.json) giving one or two nonnegative prices per row. The constraint still includes every odd degree beyond 7,999 via the same energy envelope. For the alternating part use the directly computed intervals through degree 7,999. All later multipliers vanish.

Each number in the table is an integer in units of $10^{-24}$. Subtract the known residual, one ordinary tail bound, and the alternating tail from the first coefficient.

| Quantity | Without alternating signs | With alternating signs |
|---|---:|---:|
| Lower first coefficient | 691983028103682800770077 | 691982744177232773758566 |
| Upper residual through 2,047 | 1635946694053898012 | 1330707253466806737 |
| Upper ordinary tail before correction | 47941006729452031 | 48013134579043604 |
| Upper ordinary tail after correction | 43288926273327736 | 43349225854936278 |
| Upper alternating tail | 0 | 12755659957755943 |
| Lower visibility before correction | 691981344215982017420034 | 691981352701184770152282 |
| **Lower visibility after correction** | **691981348868062473544329** | **691981357365093494259608** |

The additional group and reweighting improve the certificate by $0.000000008497031020715279$. The full bound before the ordinary correction already exceeds the corrected bound without that group. The reciprocal comparison uses integer cross multiplication.

## Replay

From `oqm-n11` run with Python 3.9 or later

```sh
python3 -B -m unittest test_verify test_response test_dense test_wide
python3 -B verify_wide.py
python3 -B cross_wide.py
python3 -B limit_wide.py
```

[verify_wide.py](../verify_wide.py) uses decimal fixed point and convolution. [cross_wide.py](../cross_wide.py) uses binary fixed point, direct character sums, and symmetric product bounds. These two calculations share the underlying projection intervals, weights and proposed prices. Each requires agreement with the same five integer estimates in each column.

For the independent reconstruction from heights, run

```sh
python3 -B wide/zones.py
python3 -B wide/rebuild.py
```

Both require C++17 and signed 128-bit integers. The sector rebuild also requires 64-bit `long`, arithmetic right shifts, GMP with its C++ wrapper, and about 4.4 GB of temporary disk space. On macOS it locates GMP via Homebrew. Set `CXX` to the compiler executable if needed. Each temporary directory is removed after use.

## Lean scope

[Endpoint.lean](../N11/Wide/Endpoint.lean) proves the comparison to the previous result, the three-part residual inequality, the reciprocal and locality at the full stated endpoint. The locality theorem assumes bounded measurable responses with the stated integral identity and four numerical bounds. [SignAveraging.lean](../N11/SignAveraging.lean) supplies the implication for all finite projective tests. [Identity.lean](../N11/Wide/Identity.lean) removes the identity from the assumptions. `wide_certificate` and `sign_certificate` need only the four numerical bounds, stated for explicit double integrals over the sphere. The numerical enclosures of those integrals are external to Lean.

From the N11 root after `lake exe cache get`, run

```sh
python3 -B audit_wide.py
```

The [audit](../audit_wide.py) compiles the local proof with its N11 dependencies and the [small-moment comparison](../upper/MOMENTS.md), checks the declarations' axiom reports and invokes the Lean kernel checker. The [verification record](verification.txt) gives the results and hashes.
