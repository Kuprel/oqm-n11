# N11 · A better local model for two-qubit Werner states

A [certificate with free sign patterns](cells/README.md) gives the computer-assisted lower bound **$v_{\rm proj}\ge 0.691983842665865390048915$**, hence $`K_G(3)\lt 1.445120447`$. It covers single-copy projective measurements on the two-qubit Werner state. The [paper](paper.md) gives the whole proof in one place, including the step from finite lists of directions to all directions. The sharp value remains open. [Reading order](#reading-order-and-credits) and credits are at the end.

The lower bound was submitted to Open Quantum Problems on 22 December 2026 as [issue 192](https://github.com/jpbruneton/open_quantum_problems/issues/192), first at $0.691981357365$. It was withdrawn the same day, before any review, because the improvement is small. No error was found.

The [angular upper bound](upper/README.md) has a [local check of the small-moment case](upper/MOMENTS.md). The remaining numerical input is the cap estimate from [Pokutta’s dyadic rotations](https://lemmata.iol.berlin/grothendieck-lower-bounds/dyadic-rotations). The exhaustive rotation search behind that estimate has not been rerun here. With that input the interval is

```math
0.691983842665865390048915 \le v_{\rm proj}<0.69235534478.
```

Here $v$ is the singlet weight in $v|\psi^-\rangle\langle\psi^-|+(1-v)I/4$. A complete solution would identify a single threshold, prove locality through that value and prove the existence of a finite Bell violation at each higher visibility. General POVMs have a separate threshold.

## Current result and replay

The interval has width $0.000371502114134609951085$. A [numerical search](upper/CEILING.md) suggests that the threshold is below about $0.691987$, so most of this width would come from the upper bound. That is evidence and not a proof.

From the repository root with Python 3.9 or later run

```sh
python3 -B -m unittest test_cells
python3 -B verify_cells.py
python3 -B cross_cells.py
```

See the [rebuild command](cells/README.md#replay), the [Lean theorem assuming three numerical bounds](N11/Cells/Identity.lean), the [verification record](cells/verification.txt) and the [upper-bound checks](upper/README.md#replay). The integral identity and the step to all directions are proved in Lean. The numerical interval computations are outside Lean.

## Earlier certificate with alternating bands

The [degree-2,047 calculation with alternating bands](wide/README.md) gave $v_{\rm proj}\ge 0.691981357365093494259608$. Without the 158 alternating pairs the checked value is $0.691981348868062473544329$. A [separate limit on the method](wide/LIMIT.md) shows that its sign functions stay below $0.69198245$ with any weights and latitudes, even with any additional pairs satisfying $|c_1|\le0.006$. The new pairs pass that limit.

```sh
python3 -B -m unittest test_verify test_response test_dense test_wide
python3 -B verify_wide.py
python3 -B cross_wide.py
python3 -B limit_wide.py
```

## Earlier 2,048-sector certificate

The [equatorial strip model](dense/README.md) gave a lower bound of $0.691978388760545122496191$. It used 179 mixture components with 178 distinct sign pairs.

The [original 177 pairs](dense/LIMIT.md) have coefficient margin below 0.69198213 even with arbitrary weights and continuous latitude distributions. A [new response](dense/README.md#adding-an-equatorial-strip) flips the hemisphere sign in a narrow strip around the equator. It lies outside the original family and raises the verified lower bound by a further $0.000000000013148964781378$ after reweighting. The limit on the original family gives no upper bound on N11.

Run from this directory with Python 3.9 or later.

~~~sh
python3 -B -m unittest test_dense
python3 -B verify_dense.py
python3 -B cross_dense.py
python3 -B fixed_shapes.py
python3 -B strip.py
~~~

The [full replay](dense/README.md#replay) recomputes the projections from the sign heights. The [verification record](dense/verification.txt) and [Lean scope](dense/README.md#lean-scope) describe the numerical checks and conditional proofs.

## Reproduce the response certificate

The earlier [154-pair model](response/README.md) gives a lower bound of 0.691971423797253196237528.

The two checks use the [sign heights and probabilities](response/signs.json) and [stored projection intervals](response/coefficients.txt). They require Python 3.9 or later and no download. Run from this directory.

```sh
python3 -B -m unittest test_verify test_response
python3 -B verify_response.py
python3 -B cross_response.py
python3 -B window.py
```

To recompute every projection interval from the sign heights, compile the C++17 code with GMP. On a Mac with Homebrew run

```sh
gmp_prefix="$(brew --prefix gmp)"
clang++ -O3 -std=c++17 -isystem "$gmp_prefix/include" -L"$gmp_prefix/lib" profiles.cpp -lgmpxx -lgmp -o profiles
python3 -B verify_response.py --profiles ./profiles
```

On Linux with GMP in the compiler's search path, use `g++ -O3 -std=c++17 profiles.cpp -lgmpxx -lgmp -o profiles`. The height-only rebuild must agree byte for byte with the saved intervals. See the [verification log](response/verification.txt) for the integer results and the audited Lean declarations.

The [cutoff analysis](response/WINDOW.md) shows that optimizing the full response hull at the present cutoff would come within $0.000000206$ of the projective threshold. The computed 154-pair law supplies a lower bound on that optimum. The angular upper bound above uses a different Bell functional. Bounding the optimum of this particular response hull more closely remains open. The script `window.py` checks the cutoff constants only.

## A separate series representation

The [series note](output/pdf/N11-visibility-series.pdf) derives a positive series for the projective threshold with a proved truncation error, and gives a second construction of local models and Bell tests. The [code and checks](series/README.md) cover the first two terms, the first nontrivial paired example and the scope of the Lean proof. The matrices grow too quickly to improve the numerical bound above. The series is an exact representation, and a sharp evaluation of the constant remains open.

A [second determinant series](series/RATIONAL.md) uses Cartesian directions and finite power sums. Lean proves its equality to the physical projective threshold, endpoint locality and truncation error. These coefficients are independent of the spherical quadrature in the note.

## Reproduce the earlier 92-pair certificate

The [original analysis](NOTE.md) and the weights in [law.json](law.json) give the earlier lower bound of $0.691955446332438414673519$. This comparison uses the original external archive.

Use Python 3.9 or later. The verifier uses only the standard library. From this directory run

```sh
python3 -B -m unittest test_verify
python3 verify.py inputs.zip --compare
```

A local copy of the [source archive](https://lemmata.iol.berlin/build/verification-531525fc93d8d309988afe93bba81bab.zip) is excluded from Git. If needed, retrieve it with

```sh
curl --fail --location --output inputs.zip https://lemmata.iol.berlin/build/verification-531525fc93d8d309988afe93bba81bab.zip
```

The verifier requires SHA-256 `a4ceb8d96c96c253c7b3a50cf4e604451a5624910d2ccd1751d2c7f530108974`. It reads four JSON data files directly from the ZIP, without executing any code in it. Their origin is [Pokutta's conditional law](https://lemmata.iol.berlin/grothendieck-lower-bounds/profile-latitudes) and the [Marseille Team Maths profiles and character filter](https://hexagonmath.org/pdf/2612.01243v1).

The optional comparison reproduces the reference margin, then checks the sign inequality using the original harmonic intervals. The default calculation reads [coefficients.txt](coefficients.txt) and verifies its digest. It contains one row for each odd degree from 1 through 1,023. After the degree come 92 triples giving lower and upper projection products and lower average energies in units of $2^{-51}$. Each of the 20,240 overlapping product intervals is compared to the original table.

| Inputs | Lower bound on projective visibility |
|---|---:|
| Published joint law through degree 439 | 0.691938456143579654902482 |
| Same table with sign disagreements | 0.691938469505023554070198 |
| Recomputed table through degree 1,023 | 0.691940183548347490699042 |
| Reference law with sign disagreements | 0.691940214783833537574120 |
| New law before sign disagreements | 0.691955439806417550361072 |
| **New law with sign disagreements** | **0.691955446332438414673519** |

The final margin is compared to the claimed upper bound on $K_G(3)$ by integer cross multiplication. A displayed decimal reciprocal is for convenience.

## Rebuild the earlier projection intervals

For a full replay use a C++17 compiler with 128-bit integers, 64-bit long and GMP including its C++ interface. On a Mac the following commands locate Homebrew's GMP.

```sh
gmp_prefix="$(brew --prefix gmp)"
clang++ -O3 -std=c++17 -isystem "$gmp_prefix/include" -L"$gmp_prefix/lib" profiles.cpp -lgmpxx -lgmp -o profiles
python3 verify.py inputs.zip --profiles ./profiles --compare
```

On Linux with GMP installed in the compiler's search path use `g++ -O3 -std=c++17 profiles.cpp -lgmpxx -lgmp -o profiles`. Rebuilding may take several minutes. The generated text must match SHA-256 `16dfcae2d3ca1e35510200b3dbdc2cdfd27129e89146a4f23a56b7c98d7f17dc`.

## Lean scope

Lean and Mathlib are pinned to 4.33.0. With Elan and Python 3.9 or newer, run these commands from the repository root.

```sh
lake exe cache get
./verify.sh
```

The [audit](audit.py) builds the [full library](N11.lean), including the [noisy singlet](N11/NoisyBell.lean) and [measurement definitions](N11/Measurement.lean). It checks the named axiom reports, audits every local declaration and checks kernel replay of each source module. The [standalone verification log](output/verification.txt) covers Lean and the Python unit tests, including the series and upper-bound checks. The tests use the standard library. Only the separate 92-pair comparison above requires the external input archive.

- [WernerVisibility](N11/WernerVisibility.lean) links the actual measurement probabilities to the sign-polytope threshold, including arbitrary finite families of projectors and separate POVM monotonicity.
- [BellEnumeration](N11/BellEnumeration.lean) supplies explicit rational algorithms with a proved $2^{-n}$ error width for every $n$. The exhaustive algorithm is computationally impractical. The numeric results above use the harmonic argument.
- [HarmonicTail](N11/HarmonicTail.lean) proves the three-sign inequality after averaging, the remaining-energy estimate and two Legendre stability lemmas.
- [WernerBound](N11/WernerBound.lean) proves that the score bounds in a rounding certificate imply projective locality. Its `transfer` theorem takes the certificate as a hypothesis.
- [LegendreFrame](N11/LegendreFrame.lean) constructs a smooth Gram representation for every degree and verifies the tangent argument at a vector optimum.
- [HarmonicRounding](N11/HarmonicRounding.lean) obtains a vector optimum and proves the rounding criterion for finite Legendre expansions.
- [SignAveraging](N11/SignAveraging.lean) passes from measurable bounded responses to all finite projective tests.
- [ResponseMargin](N11/ResponseMargin.lean) checks the arithmetic and the physical conclusion assuming the response identity and the two numerical coefficient bounds.

- [Response](N11/Average/Response.lean) proves the integral identity (`Mixture.identity`) for every finite mixture of measurable responses bounded by one. The other files in [Average](N11/Average) supply the circle average, the nonnegative filter and Haar measure on the sphere.
- [Signs](N11/Average/Signs.lean) defines the sector and band signs and proves they are measurable, bounded and odd.
- [Wide/Identity](N11/Wide/Identity.lean) proves the earlier endpoint from four numerical bounds on explicit coefficients.
- [AllDirections](N11/AllDirections.lean) proves that locality for all finite lists of directions gives one local model for all directions at once.
- [Cells/Signs](N11/Cells/Signs.lean) proves that every cell pattern is measurable, bounded and odd. [Cells/Identity](N11/Cells/Identity.lean) proves the current endpoint for all directions from three numerical bounds.

The projection integrals for the supplied signs and the integer verification remain outside Lean. [CheckWerner](checks/CheckWerner.lean) lists the precise audited declarations.

## Reading order and credits

The [paper](paper.md) is self-contained. The notes behind it have more detail on the data and the earlier versions. Read them in this order.

1. [response/README.md](response/README.md) has the local model, the polynomial and the proof that its coefficient margin is a visibility.
2. [NOTE.md](NOTE.md) has the measurement convention, the rotation law and the inequality that limits the tail.
3. [dense/README.md](dense/README.md) has the recurrence for the projections, with its rounding errors.
4. [wide/README.md](wide/README.md) has the extension to degree 2,047.
5. [cells/README.md](cells/README.md) has the current data and numbers.

The method and the starting data are not mine.

- The sector sign profiles come from [Marseille Team Maths](https://hexagonmath.org/2612.01243v1), licensed [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). The files `response/signs.json` and `dense/signs.json` are modified and refined versions of that data. The search for the patterns in `cells` started in part from them. The harmonic construction, the central rotation filter and the way of bounding the spherical integrals are also from that paper.
- Choosing the latitude conditionally on the profile is due to [Sebastian Pokutta](https://lemmata.iol.berlin/grothendieck-lower-bounds/profile-latitudes).
- The relation $v_{\rm proj}=1/K_G(3)$ is due to [Acín, Gisin and Toner](https://arxiv.org/abs/quant-ph/0606138).
- Tomás Correia obtained $`v_{\rm proj}\gt 0.69197438`$, also starting from the Marseille profiles ([19 December 2026](https://doi.org/10.5281/zenodo.25418786)). Prospe Labs obtained $K_G(3)\le1.4451349$, that is $v_{\rm proj}\ge0.69197693$, with strategies of their own ([2 December 2026](https://github.com/Prospe-Labs/kg-window-bounds)). No data from either is used here.

## AI use

Brett Kuprel directed the project. The arguments, software, Lean proofs and notes were produced with AI coding assistants. The project files do not record which assistant wrote which part. Anthropic Claude reran the checks in December 2026, found the cell patterns, and wrote their certificate, the paper, the Lean proofs of the integral identity and of the step to all directions, and this section.
