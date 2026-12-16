# The 73 OpenAI modules behind the conditional grid calculation

The root is `FieldTarget.LiuCylinder.conclusion`. This is the **forward** implication from a weight bound to the all-field statement. The [audit](LiuAudit.lean) follows declaration dependencies in types, definitions and proof terms. [Counts and loaded-only modules](closure.json) are separate. [CompareRoutes](CompareRoutes.lean), the reverse implication and the extra readers are outside this root.

The closure contains 1,759 OpenAI declarations. A **direct** module has at least one of the 200 edges from a declaration outside OAI to one inside it. These edges hit 72 distinct declarations in 26 modules, including 190 edges in theorem proof terms. The other 47 modules enter through other OpenAI modules. An edge can refer to a type or a definition. These are counts for this implementation, and do not imply logical necessity.

| Work | Modules | Direct | Declarations |
|---|---:|---:|---:|
| Zeta, continuation and reflection | 8 | 5 | 32 |
| Frobenius and prime residues | 8 | 8 | 72 |
| Gaussian contour and phase | 6 | 5 | 99 |
| Places, adeles, characters and prime ideals | 25 | 5 | 796 |
| Hecke integrals and analytic estimates | 24 | 2 | 724 |
| Finite interpolation | 2 | 1 | 36 |

## Which parts use the same arguments?

Counts below overlap. The columns list the OpenAI dependencies of a single declaration, including itself for an OpenAI declaration. The last column gives the module numbers for the smaller of the included and excluded sets.

| Starting declaration | Count | Module numbers |
|---|---:|---|
| `existsContinuation` | 52 | all except 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 26, 43, 45, 69, 71, 72 |
| `OrbitAnalyticTurn.identity` | 60 | all except 2, 9, 10, 11, 12, 14, 16, 17, 18, 19, 20, 69, 72 |
| `LiuOneWeight.analytic` | 60 | all except 2, 9, 10, 11, 12, 14, 16, 17, 18, 19, 20, 69, 72 |
| `LiuOneWeight.sign` | 2 | 1, 16 |
| `LiuOneWeight.detect` | 1 | 1 |
| `LiuGaussian.vanish` | 8 | 3, 4, 9, 10, 11, 12, 14, 17 |
| `AxisLayer.right` | 53 | all except 2, 4, 5, 6, 7, 8, 9, 10, 11, 12, 14, 16, 17, 18, 19, 20, 26, 45, 69, 72 |
| `allRH_of_twelfth_root_sextic_overfield_RH` | 0 | none |
| `LiuImport.strip` | 71 | all except 69, 72 |
| `LiuGrid.two_limits` | 60 | all except 4, 5, 6, 7, 8, 9, 10, 11, 12, 14, 17, 26, 45 |

The two matrix files in the interpolation group control the inverse of the finite grid. They have no role in the arithmetic tensor obstruction. The Gaussian part needs the contour and residue estimates. The larger group of shared dependencies comes through the continuation and prime-residue proofs. Replacing a call to one of them can leave another use of the same underlying theorem.

## Module inventory

Names link to the pinned OpenAI source. The prefixes `OAI.NumberTheory.ExtendedRiemannHypothesis` and `OAI.NumberTheory.Transcendence` are shortened here. The number after “direct” counts distinct declarations referenced from outside OAI. The last section gives the exact paths.

### Zeta, continuation and reflection

| No. | Module | Used | Entry | What it supplies |
|---:|---|---:|---|---|
| 1 | [`DedekindZeta`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/ExtendedRiemannHypothesis/DedekindZeta.lean) | 16 | direct × 10 | The entire pole-removed Dedekind function, restoration of the pole, normal form, order and zero identities. |
| 2 | [`HolomorphicIntegral`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/ExtendedRiemannHypothesis/HolomorphicIntegral.lean) | 2 | indirect | Differentiation under a parameter integral in the proof of reflection. |
| 16 | [`Rational`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/ExtendedRiemannHypothesis/Rational.lean) | 3 | direct × 2 | Identify the rational Dedekind function with Riemann zeta and calibrate the rational ideal count. |
| 18 | [`Zeta.Continuation`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/ExtendedRiemannHypothesis/Zeta/Continuation.lean) | 1 | direct × 1 | Construct the pole-removed entire continuation together with the strip-zero reflection. |
| 19 | [`Zeta.Reflection`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/ExtendedRiemannHypothesis/Zeta/Reflection.lean) | 4 | indirect | Obtain reflection of Hecke zeros using nonvanishing of the standard local factors. |
| 20 | [`Zeta.Symmetry`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/ExtendedRiemannHypothesis/Zeta/Symmetry.lean) | 2 | direct × 1 | Specify the reflected-zero and continuation properties consumed by the field argument. |
| 21 | [`Zeta.Trivial`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/ExtendedRiemannHypothesis/Zeta/Trivial.lean) | 3 | direct × 1 | Identify the trivial Hecke L-function with Dedekind zeta and construct its continuation. |
| 22 | [`Zeta.Uniqueness`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/ExtendedRiemannHypothesis/Zeta/Uniqueness.lean) | 1 | indirect | Uniqueness for the meromorphic identification used for the trivial character. |

### Frobenius and prime residues

| No. | Module | Used | Entry | What it supplies |
|---:|---|---:|---|---|
| 3 | [`Primes.Dirichlet`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/ExtendedRiemannHypothesis/Primes/Dirichlet.lean) | 9 | direct × 9 | The weighted prime Dirichlet series, its residues and boundary normalization, including dLog. |
| 4 | [`Primes.DirichletAPI`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/ExtendedRiemannHypothesis/Primes/DirichletAPI.lean) | 10 | direct × 6 | Linearity, finite changes, conjugation, local finiteness and uniqueness for those residues. |
| 5 | [`Primes.Frob`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/ExtendedRiemannHypothesis/Primes/Frob.lean) | 6 | direct × 4 | Places with given arithmetic Frobenius, their mass, primeWeight and complete splitting. |
| 6 | [`Primes.FrobAPI`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/ExtendedRiemannHypothesis/Primes/FrobAPI.lean) | 19 | direct × 4 | Identity Frobenius detects splitting. Bounds on mass and dLog give positive controlled weights. |
| 7 | [`Primes.FrobRestrict`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/ExtendedRiemannHypothesis/Primes/FrobRestrict.lean) | 5 | direct × 1 | Almost every prime is unramified. The automorphisms fixing a subfield correspond to residue degree one below. |
| 8 | [`Primes.FrobZeta`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/ExtendedRiemannHypothesis/Primes/FrobZeta.lean) | 1 | direct × 1 | Push down the weighted place sum to a count of degree-one primes using eventually_sum_ones. |
| 13 | [`Primes.Hecke`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/ExtendedRiemannHypothesis/Primes/Hecke.lean) | 21 | direct × 1 | Residues of Hecke prime series and their behavior at real part one, including the trivial character. |
| 15 | [`Primes.Zeta`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/ExtendedRiemannHypothesis/Primes/Zeta.lean) | 1 | direct × 1 | Read the negative order of Dedekind zeta as the residue of the degree-one prime sum. |

### Gaussian contour and phase

| No. | Module | Used | Entry | What it supplies |
|---:|---|---:|---|---|
| 9 | [`Primes.Gaussian.Bounds`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/ExtendedRiemannHypothesis/Primes/Gaussian/Bounds.lean) | 21 | direct × 3 | Admissible Gaussian scales, error exponential, tail, high-edge and left-edge bounds. |
| 10 | [`Primes.Gaussian.Contour`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/ExtendedRiemannHypothesis/Primes/Gaussian/Contour.lean) | 17 | direct × 3 | Shift the finite rectangle, charge the other three edges and truncate the prime tail. GoodBox.lower supplies the forward bound. |
| 11 | [`Primes.Gaussian.Kernel`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/ExtendedRiemannHypothesis/Primes/Gaussian/Kernel.lean) | 11 | direct × 3 | Gaussian density and exponential kernel. Includes inversion, normalization and differentiability. |
| 12 | [`Primes.Gaussian.Mellin`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/ExtendedRiemannHypothesis/Primes/Gaussian/Mellin.lean) | 12 | direct × 2 | Vertical-line integral at real part two, interchanging the prime sum with it and estimating its tails. |
| 14 | [`Primes.Select.Dominance`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/ExtendedRiemannHypothesis/Primes/Select/Dominance.lean) | 3 | direct × 3 | Definitions of the score and phase used by our leading-term and phase-selection proofs. |
| 17 | [`Rectangle`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/ExtendedRiemannHypothesis/Rectangle.lean) | 35 | indirect | Contour integration around a rectangle and its residue contributions. |

### Places, adeles, characters and prime ideals

| No. | Module | Used | Entry | What it supplies |
|---:|---|---:|---|---|
| 23 | [`Arith.Adele.Defs`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Transcendence/Arith/Adele/Defs.lean) | 77 | indirect | Adeles, ideles, diagonal maps and restricted product structures for characters and integration. |
| 24 | [`Arith.Adele.Ideal`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Transcendence/Arith/Adele/Ideal.lean) | 34 | indirect | Compact representatives, unit balls, discrete principal subgroup and finite-index results. |
| 25 | [`Arith.Adele.Ray`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Transcendence/Arith/Adele/Ray.lean) | 25 | indirect | Local neighborhoods and product control for varying places and restricted products. |
| 26 | [`Arith.Adelic.Defs`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Transcendence/Arith/Adelic/Defs.lean) | 53 | indirect | Algebraic closures, local embeddings and averaging over places above a base place. |
| 27 | [`Arith.Artin.AnalyticDedekind`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Transcendence/Arith/Artin/AnalyticDedekind.lean) | 14 | indirect | Express the Dedekind ideal sum by an Euler product and control omission of factors. |
| 28 | [`Arith.CFT.Char`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Transcendence/Arith/CFT/Char.lean) | 48 | indirect | Continuous algebraic characters, their group operations, kernels and local constancy. |
| 29 | [`Arith.CFT.Hecke`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Transcendence/Arith/CFT/Hecke.lean) | 64 | direct × 2 | Hecke characters, principal invariance, the trivial character and local Euler factors. |
| 30 | [`Arith.CFT.HeckeExt`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Transcendence/Arith/CFT/HeckeExt.lean) | 2 | indirect | Triviality on the diagonal and eventual absence of ramification for Hecke characters. |
| 31 | [`Arith.CFT.HeckeFinite`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Transcendence/Arith/CFT/HeckeFinite.lean) | 11 | indirect | Finite-order and absolute-value bounds on character components and the character kernel. |
| 32 | [`Arith.Local.Basic`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Transcendence/Arith/Local/Basic.lean) | 6 | indirect | Integral subrings of nonarchimedean completions and their compactness and openness. |
| 33 | [`Arith.Place.Approx`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Transcendence/Arith/Place/Approx.lean) | 25 | indirect | Approximation at places, local norm steps and properties of the completed field. |
| 34 | [`Arith.Place.BaseField`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Transcendence/Arith/Place/BaseField.lean) | 16 | indirect | Sign at real and complex places and its interaction with units and paths. |
| 35 | [`Arith.Place.Below`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Transcendence/Arith/Place/Below.lean) | 4 | direct × 1 | Index the finite places above a rational prime and bound their number. |
| 36 | [`Arith.Place.Defs`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Transcendence/Arith/Place/Defs.lean) | 172 | direct × 5 | Places as height-one primes or infinite embeddings, degree, ramification, inertia, completion and weight. |
| 37 | [`Arith.Place.Infinity`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Transcendence/Arith/Place/Infinity.lean) | 33 | indirect | Identify archimedean completions with the real or complex models used for integration. |
| 38 | [`Arith.Place.Padic`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Transcendence/Arith/Place/Padic.lean) | 39 | indirect | Local p-adic completion structures and embeddings used in finite-place comparisons. |
| 39 | [`Arith.Place.Product`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Transcendence/Arith/Place/Product.lean) | 26 | direct × 1 | Normalize local degrees and weights. In particular the rational place has degree one. |
| 40 | [`Arith.Place.Relative`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Transcendence/Arith/Place/Relative.lean) | 13 | indirect | Uniformizers, local orders and units in extensions of places. |
| 41 | [`Arith.Place.RelativeLemmas`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Transcendence/Arith/Place/RelativeLemmas.lean) | 1 | indirect | The order of a local algebra unit, used for compact representatives. |
| 42 | [`Arith.Place.Value`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Transcendence/Arith/Place/Value.lean) | 64 | indirect | Valuations, absolute values, countability and the finite set of places over a prime. |
| 43 | [`Arith.Prime.PrimeIdeal`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Transcendence/Arith/Prime/PrimeIdeal.lean) | 21 | direct × 1 | Degree-one places and regrouping prime ideals over rational primes, with norm bounds. |
| 44 | [`Arith.Prime.Summable`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Transcendence/Arith/Prime/Summable.lean) | 1 | indirect | Absolute convergence over ideal norms for the Euler and Dirichlet series. |
| 45 | [`Arith.RingOfIntegers`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Transcendence/Arith/RingOfIntegers.lean) | 1 | indirect | The commuting scalar action on the ring of integers for automorphisms and Frobenius. |
| 68 | [`Basic`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Transcendence/Basic.lean) | 1 | indirect | The algebraic closure of the rationals used for character values. |
| 71 | [`PeriodRelations.Frobenius.CharacterSums`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Transcendence/PeriodRelations/Frobenius/CharacterSums.lean) | 45 | indirect | Frobenius character-sum coefficients, logarithmic derivatives, their poles and the holomorphic remainder. |

### Hecke integrals and analytic estimates

| No. | Module | Used | Entry | What it supplies |
|---:|---|---:|---|---|
| 46 | [`Arith.Thesis.Continuation`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Transcendence/Arith/Thesis/Continuation.lean) | 20 | indirect | Construct meromorphic Hecke L-functions and compare with their archimedean factors. |
| 47 | [`Arith.Thesis.Fourier`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Transcendence/Arith/Thesis/Fourier.lean) | 48 | indirect | Fourier transform and inversion on the local and global test functions. |
| 48 | [`Arith.Thesis.FourierSeries`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Transcendence/Arith/Thesis/FourierSeries.lean) | 6 | indirect | Fourier expansion after passing to the compact quotient, used in Poisson summation. |
| 49 | [`Arith.Thesis.Functional`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Transcendence/Arith/Thesis/Functional.lean) | 67 | indirect | Completed functional equation, duality and meromorphic normalization for global zeta integrals. |
| 50 | [`Arith.Thesis.Global`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Transcendence/Arith/Thesis/Global.lean) | 69 | indirect | Assemble restricted products of local test functions and their local twists. |
| 51 | [`Arith.Thesis.Growth`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Transcendence/Arith/Thesis/Growth.lean) | 17 | indirect | Decay, summability and continuity needed in the periodized global sums. |
| 52 | [`Arith.Thesis.Integration`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Transcendence/Arith/Thesis/Integration.lean) | 20 | indirect | Integration of restricted products and slicing a global integral into local factors. |
| 53 | [`Arith.Thesis.L`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Transcendence/Arith/Thesis/L.lean) | 30 | direct × 2 | The interface for Hecke L-functions, their analyticity, orders and meromorphic normal forms. |
| 54 | [`Arith.Thesis.LTheory`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Transcendence/Arith/Thesis/LTheory.lean) | 4 | direct × 1 | Assemble the Hecke L-theory from continuation, functional equation and nonvanishing. |
| 55 | [`Arith.Thesis.Local`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Transcendence/Arith/Thesis/Local.lean) | 84 | indirect | Local test functions, finite-place indicators and the additive character. |
| 56 | [`Arith.Thesis.LocalHaar`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Transcendence/Arith/Thesis/LocalHaar.lean) | 64 | indirect | Local Haar measures and integrability of powers at finite and infinite places. |
| 57 | [`Arith.Thesis.Measure`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Transcendence/Arith/Thesis/Measure.lean) | 25 | indirect | Principal-domain integration, inversion, unfolding and normalization of volume. |
| 58 | [`Arith.Thesis.Mellin`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Transcendence/Arith/Thesis/Mellin.lean) | 32 | indirect | Local Mellin zeta integrals and Euler denominators. Control their convergence and twists. |
| 59 | [`Arith.Thesis.Mero`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Transcendence/Arith/Thesis/Mero.lean) | 6 | indirect | Evaluate and compare meromorphic representatives away from their exceptional points. |
| 60 | [`Arith.Thesis.Nonvanishing`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Transcendence/Arith/Thesis/Nonvanishing.lean) | 10 | indirect | Recover the order at one by excluding unwanted zeros through the cyclic character calculation. |
| 61 | [`Arith.Thesis.Poisson`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Transcendence/Arith/Thesis/Poisson.lean) | 14 | indirect | Poisson summation for the theta kernel from the global Fourier calculation. |
| 62 | [`Arith.Thesis.Positive`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Transcendence/Arith/Thesis/Positive.lean) | 22 | indirect | Positive cone and derivative estimates supporting the nonvanishing argument. |
| 63 | [`Arith.Thesis.Psi`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Transcendence/Arith/Thesis/Psi.lean) | 58 | indirect | Additive characters and dual balls, including the finitely many exceptional places. |
| 64 | [`Arith.Thesis.Spec`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Transcendence/Arith/Thesis/Spec.lean) | 2 | indirect | Product over places needed to assemble the local factors. |
| 65 | [`Arith.Thesis.Standard`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Transcendence/Arith/Thesis/Standard.lean) | 39 | indirect | Standard test functions and the nonzero archimedean gamma factors needed for reflection. |
| 66 | [`Arith.Thesis.Unfold`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Transcendence/Arith/Thesis/Unfold.lean) | 9 | indirect | Translate, tile and unfold the fundamental domain in the global integral. |
| 67 | [`Arith.Thesis.Zeta`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Transcendence/Arith/Thesis/Zeta.lean) | 17 | indirect | Global zeta integral, theta decomposition, product, continuation, order and functional equation. |
| 70 | [`MixedTate.Rankin.Domain`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Transcendence/MixedTate/Rankin/Domain.lean) | 4 | indirect | The exact tiling lemma for the unfolding integral. This use concerns domains of integration. |
| 73 | [`Shared.Wave`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Transcendence/Shared/Wave.lean) | 57 | indirect | Schwartz and Mellin properties of the real and complex wave functions used by the standard test. |

### Finite interpolation

| No. | Module | Used | Entry | What it supplies |
|---:|---|---:|---|---|
| 69 | [`MatrixApprox.Defs`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Transcendence/MatrixApprox/Defs.lean) | 6 | indirect | Small matrix and inverse-entry bounds used by the Vandermonde estimate. |
| 72 | [`Shared.Grid.Vandermonde`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Transcendence/Shared/Grid/Vandermonde.lean) | 30 | direct × 3 | Bound inverse Vandermonde entries for the original finite interpolation grid. |

## Paths from the root

Open a row for a shortest path to the module and all direct calls across its boundary. The paths come from the breadth-first order in the saved graph. An arrow points from a declaration to one of its dependencies.

<details>
<summary>1 · DedekindZeta</summary>

`FieldTarget.LiuCylinder.conclusion` → `FieldTarget.LiuGrid.of_line` → `OAI.NumberTheory.ExtendedRiemannHypothesis.IsContinuation.entire`

- `OAI.NumberTheory.ExtendedRiemannHypothesis.IsContinuation.entire` is referenced by `FieldTarget.LiuGrid.of_line`, `FieldTarget.Series.entire`.
- `OAI.NumberTheory.ExtendedRiemannHypothesis.IsContinuation` is referenced by `FieldTarget.AxisLayer.right`, `FieldTarget.LiuGrid.line_of_strip`, `FieldTarget.LiuGrid.of_line`, `FieldTarget.LiuGrid.two_limits`, `FieldTarget.LiuGrid.zeros`, `FieldTarget.LiuImport.top`, `FieldTarget.LiuOneWeight.analytic`, `FieldTarget.LiuOneWeight.detect`, `FieldTarget.LiuOneWeight.sign`, `FieldTarget.OrbitAnalyticTurn.boundary`, `FieldTarget.OrbitAnalyticTurn.fixed`, `FieldTarget.OrbitAnalyticTurn.identity`, `FieldTarget.Prefix.ideal_approx`, `FieldTarget.Prefix.ideal_sum`, `FieldTarget.Prefix.precision`, `FieldTarget.PrimePairs.RelativeERH.from_right`, `FieldTarget.PrimePairs.RelativeSelector.continuation_dedekind`, `FieldTarget.PrimePairs.RelativeSelector.order_detects`, `FieldTarget.PrimePairs.RelativeSelector.order_nonneg`, `FieldTarget.Recovery.reading_eq`, `FieldTarget.Recovery.reading_zero`, `FieldTarget.Series.entire`, `FieldTarget.Series.on_strip`.
- `OAI.NumberTheory.ExtendedRiemannHypothesis.IsContinuation.eqOn` is referenced by `FieldTarget.LiuGrid.of_line`, `FieldTarget.Prefix.ideal_sum`, `FieldTarget.Series.on_strip`.
- `OAI.NumberTheory.ExtendedRiemannHypothesis.meromorphicZeta` is referenced by `FieldTarget.AxisLayer.right`, `FieldTarget.LiuGrid.line_of_strip`, `FieldTarget.LiuOneWeight.detect`, `FieldTarget.LiuOneWeight.sign`, `FieldTarget.OrbitAnalyticTurn.boundary`, `FieldTarget.OrbitAnalyticTurn.fixed`, `FieldTarget.Prefix.ideal_approx`, `FieldTarget.PrimePairs.RelativeERH.from_right`, `FieldTarget.PrimePairs.RelativeSelector.continuation_dedekind`, `FieldTarget.PrimePairs.RelativeSelector.orderPerDegree`, `FieldTarget.PrimePairs.RelativeSelector.orderPerDegree.eq_1`, `FieldTarget.PrimePairs.RelativeSelector.order_detects`, `FieldTarget.PrimePairs.RelativeSelector.order_nonneg`.
- `OAI.NumberTheory.ExtendedRiemannHypothesis.meromorphicZeta_zero_iff` is referenced by `FieldTarget.LiuGrid.line_of_strip`, `FieldTarget.PrimePairs.RelativeERH.from_right`.
- `OAI.NumberTheory.ExtendedRiemannHypothesis.IsContinuation.meromorphicNFAt` is referenced by `FieldTarget.LiuOneWeight.sign`, `FieldTarget.PrimePairs.RelativeSelector.order_detects`.
- `OAI.NumberTheory.ExtendedRiemannHypothesis.IsContinuation.meromorphicZeta_eq` is referenced by `FieldTarget.Prefix.ideal_approx`, `FieldTarget.PrimePairs.RelativeERH.from_right`, `FieldTarget.PrimePairs.RelativeSelector.continuation_dedekind`.
- `OAI.NumberTheory.ExtendedRiemannHypothesis.IsContinuation.one_ne_zero` is referenced by `FieldTarget.AxisLayer.right`.
- `OAI.NumberTheory.ExtendedRiemannHypothesis.IsContinuation.analyticAt` is referenced by `FieldTarget.Prefix.ideal_approx`, `FieldTarget.PrimePairs.RelativeERH.from_right`, `FieldTarget.PrimePairs.RelativeSelector.continuation_dedekind`, `FieldTarget.PrimePairs.RelativeSelector.order_nonneg`.
- `OAI.NumberTheory.ExtendedRiemannHypothesis.IsContinuation.order_ne_top` is referenced by `FieldTarget.LiuOneWeight.sign`, `FieldTarget.PrimePairs.RelativeSelector.order_detects`.

</details>

<details>
<summary>2 · HolomorphicIntegral</summary>

`FieldTarget.LiuCylinder.conclusion` → `FieldTarget.LiuGrid.of_line` → `OAI.NumberTheory.ExtendedRiemannHypothesis.existsContinuation` → `OAI.NumberTheory.ExtendedRiemannHypothesis.hecke_reflect` → `_private.OAI.NumberTheory.ExtendedRiemannHypothesis.Zeta.Reflection.0.OAI.NumberTheory.ExtendedRiemannHypothesis.zero_of_standard` → `_private.OAI.NumberTheory.ExtendedRiemannHypothesis.Zeta.Reflection.0.OAI.NumberTheory.ExtendedRiemannHypothesis.analytic_localZeta` → `OAI.NumberTheory.ExtendedRiemannHypothesis.HolomorphicIntegral.differentiableAt_integral`

This module is reached indirectly.

</details>

<details>
<summary>3 · Primes.Dirichlet</summary>

`FieldTarget.LiuCylinder.conclusion` → `FieldTarget.LiuCylinder.line` → `FieldTarget.LiuCylinder.bound_iff` → `FieldTarget.LiuCylinder.test_iff` → `FieldTarget.LiuCylinder.weight_eq` → `OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.dLog`

- `OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.dLog` is referenced by `FieldTarget.AxisLayer.right`, `FieldTarget.LiuCylinder.weight_eq`, `FieldTarget.LiuOneWeight.analytic`, `FieldTarget.LiuOneWeight.rational_weight`, `FieldTarget.LiuOneWeight.split_formula`, `FieldTarget.OrbitAnalyticTurn.fixed`, `OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.primeWeight.eq_1`.
- `OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.HasResidues` is referenced by `FieldTarget.AxisLayer.right`, `FieldTarget.LiuOneWeight.analytic`, `FieldTarget.OrbitAnalyticTurn.fixed`, `_private.OrbitGaussBox.0.FieldTarget.OrbitGauss.exists_goodBox`.
- `OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.HasResidues._proof_1` is referenced by `FieldTarget.AxisLayer.right`, `_private.OrbitGaussBox.0.FieldTarget.OrbitGauss.exists_goodBox`.
- `OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.PrimeAnalytic.nonneg` is referenced by `FieldTarget.LiuOneWeight.analytic`.
- `OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.PrimeAnalytic.hasResidues` is referenced by `FieldTarget.LiuOneWeight.analytic`, `FieldTarget.OrbitGauss.boxes`, `_private.OrbitGaussBox.0.FieldTarget.OrbitGauss.exists_goodBox`.
- `OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.PrimeAnalytic.le` is referenced by `FieldTarget.LiuOneWeight.analytic`.
- `OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.PrimeAnalytic` is referenced by `FieldTarget.LiuGaussian.vanish`, `FieldTarget.LiuOneWeight.analytic`, `FieldTarget.OrbitAnalyticTurn.identity`, `FieldTarget.OrbitGauss.boxes`, `_private.LiuGaussian.0.FieldTarget.LiuGaussian.main_term`, `_private.OrbitGaussBox.0.FieldTarget.OrbitGauss.exists_goodBox`.
- `OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.PrimeAnalytic.boundary` is referenced by `FieldTarget.LiuOneWeight.analytic`, `_private.LiuGaussian.0.FieldTarget.LiuGaussian.main_term`, `_private.OrbitGaussBox.0.FieldTarget.OrbitGauss.exists_goodBox`.
- `OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.PrimeAnalytic.mk` is referenced by `FieldTarget.LiuOneWeight.analytic`, `FieldTarget.OrbitAnalyticTurn.identity`.

</details>

<details>
<summary>4 · Primes.DirichletAPI</summary>

`FieldTarget.LiuCylinder.conclusion` → `FieldTarget.LiuCylinder.line` → `FieldTarget.LiuImport.line` → `FieldTarget.LiuImport.strip` → `FieldTarget.LiuImport.top` → `FieldTarget.LiuOneWeight.analytic` → `OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.HasResidues.mul`

- `OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.HasResidues.mul` is referenced by `FieldTarget.LiuOneWeight.analytic`, `FieldTarget.OrbitAnalyticTurn.fixed`.
- `OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.HasResidues.add` is referenced by `FieldTarget.LiuOneWeight.analytic`.
- `OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.HasResidues.congr_cofinite` is referenced by `FieldTarget.LiuOneWeight.analytic`, `FieldTarget.OrbitAnalyticTurn.fixed`, `FieldTarget.OrbitAnalyticTurn.identity`.
- `OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.PrimeAnalytic.conj` is referenced by `FieldTarget.LiuGaussian.vanish`.
- `OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.HasResidues.finite` is referenced by `FieldTarget.OrbitGauss.boxes`.
- `OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.HasResidues.tendsto_residue` is referenced by `_private.OrbitGaussBox.0.FieldTarget.OrbitGauss.exists_goodBox`.

</details>

<details>
<summary>5 · Primes.Frob</summary>

`FieldTarget.LiuCylinder.conclusion` → `FieldTarget.LiuCylinder.line` → `FieldTarget.LiuCylinder.bound_iff` → `FieldTarget.LiuCylinder.test_iff` → `FieldTarget.LiuCylinder.weight_eq` → `OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Splits`

- `OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Splits` is referenced by `FieldTarget.LiuCylinder.split_iff`, `FieldTarget.LiuCylinder.weight_eq`, `FieldTarget.LiuOneWeight.analytic`, `FieldTarget.LiuOneWeight.rational_weight`, `FieldTarget.LiuOneWeight.split_formula`.
- `OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.primeWeight` is referenced by `FieldTarget.LiuOneWeight.analytic`, `FieldTarget.LiuOneWeight.rational_weight`, `FieldTarget.LiuOneWeight.split_formula`, `FieldTarget.LiuOneWeight.weight`, `FieldTarget.LiuOneWeight.weight.eq_1`, `FieldTarget.OrbitAnalyticTurn.fixed`, `FieldTarget.OrbitAnalyticTurn.identity`, `OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.primeWeight.eq_1`.
- `OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.mass` is referenced by `FieldTarget.LiuOneWeight.rational_weight`, `FieldTarget.LiuOneWeight.split_formula`, `FieldTarget.OrbitAnalyticTurn.fixed`, `OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.primeWeight.eq_1`.
- `OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.IsFrob` is referenced by `FieldTarget.OrbitAnalyticTurn.fixed`.

</details>

<details>
<summary>6 · Primes.FrobAPI</summary>

`FieldTarget.LiuCylinder.conclusion` → `FieldTarget.LiuCylinder.line` → `FieldTarget.LiuCylinder.bound_iff` → `FieldTarget.LiuCylinder.test_iff` → `FieldTarget.LiuCylinder.weight_eq` → `FieldTarget.LiuOneWeight.split_formula` → `OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.mass_one`

- `OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.mass_one` is referenced by `FieldTarget.LiuOneWeight.rational_weight`, `FieldTarget.LiuOneWeight.split_formula`.
- `OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.dLog_pos` is referenced by `FieldTarget.LiuOneWeight.analytic`.
- `OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.primeWeight_nonneg` is referenced by `FieldTarget.LiuOneWeight.analytic`, `FieldTarget.OrbitAnalyticTurn.identity`.
- `OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.primeWeight_le` is referenced by `FieldTarget.OrbitAnalyticTurn.identity`.

</details>

<details>
<summary>7 · Primes.FrobRestrict</summary>

`FieldTarget.LiuCylinder.conclusion` → `FieldTarget.LiuCylinder.line` → `FieldTarget.LiuImport.line` → `FieldTarget.LiuImport.strip` → `FieldTarget.LiuImport.top` → `FieldTarget.LiuOneWeight.analytic` → `FieldTarget.OrbitAnalyticTurn.identity` → `FieldTarget.OrbitAnalyticTurn.fixed` → `OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.IsFrob.fixes_iff`

- `OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.IsFrob.fixes_iff` is referenced by `FieldTarget.OrbitAnalyticTurn.fixed`.

</details>

<details>
<summary>8 · Primes.FrobZeta</summary>

`FieldTarget.LiuCylinder.conclusion` → `FieldTarget.LiuCylinder.line` → `FieldTarget.LiuImport.line` → `FieldTarget.LiuImport.strip` → `FieldTarget.LiuImport.top` → `FieldTarget.LiuOneWeight.analytic` → `FieldTarget.OrbitAnalyticTurn.identity` → `FieldTarget.OrbitAnalyticTurn.fixed` → `OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.eventually_sum_ones`

- `OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.eventually_sum_ones` is referenced by `FieldTarget.OrbitAnalyticTurn.fixed`.

</details>

<details>
<summary>9 · Primes.Gaussian.Bounds</summary>

`FieldTarget.LiuCylinder.conclusion` → `FieldTarget.LiuCylinder.line` → `FieldTarget.LiuCylinder.bound_iff` → `FieldTarget.LiuCylinder.test_iff` → `OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Gaussian.err`

- `OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Gaussian.err` is referenced by `FieldTarget.LiuCylinder.test_iff`, `FieldTarget.LiuGaussian.Mesh`, `FieldTarget.LiuGaussian.vanish`.
- `OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Gaussian.Window.mk` is referenced by `FieldTarget.LiuGaussian.vanish`.
- `OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Gaussian.Window` is referenced by `FieldTarget.LiuGaussian.vanish`.

</details>

<details>
<summary>10 · Primes.Gaussian.Contour</summary>

`FieldTarget.LiuCylinder.conclusion` → `FieldTarget.LiuCylinder.line` → `FieldTarget.LiuImport.line` → `FieldTarget.LiuImport.strip` → `FieldTarget.LiuImport.top` → `FieldTarget.LiuGaussian.vanish` → `OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Gaussian.GoodBox.lower`

- `OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Gaussian.GoodBox.lower` is referenced by `FieldTarget.LiuGaussian.vanish`.
- `OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Gaussian.GoodBox` is referenced by `FieldTarget.LiuGaussian.vanish`, `FieldTarget.OrbitGauss.boxes`, `_private.OrbitGaussBox.0.FieldTarget.OrbitGauss.exists_goodBox`.
- `OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Gaussian.GoodBox.mk` is referenced by `_private.OrbitGaussBox.0.FieldTarget.OrbitGauss.exists_goodBox`.

</details>

<details>
<summary>11 · Primes.Gaussian.Kernel</summary>

`FieldTarget.LiuCylinder.conclusion` → `FieldTarget.LiuCylinder.line` → `FieldTarget.LiuCylinder.bound_iff` → `FieldTarget.LiuCylinder.test_iff` → `OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Gaussian.density`

- `OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Gaussian.density` is referenced by `FieldTarget.LiuCylinder.test_iff`, `FieldTarget.LiuGaussian.Mesh`, `FieldTarget.LiuGaussian.vanish`.
- `OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Gaussian.density._proof_1` is referenced by `FieldTarget.LiuGaussian.vanish`.
- `OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Gaussian.kernel` is referenced by `FieldTarget.LiuGaussian.vanish`.

</details>

<details>
<summary>12 · Primes.Gaussian.Mellin</summary>

`FieldTarget.LiuCylinder.conclusion` → `FieldTarget.LiuCylinder.line` → `FieldTarget.LiuImport.line` → `FieldTarget.LiuImport.strip` → `FieldTarget.LiuImport.top` → `FieldTarget.LiuGaussian.vanish` → `OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Gaussian.AtTwo`

- `OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Gaussian.AtTwo` is referenced by `FieldTarget.LiuGaussian.vanish`, `FieldTarget.OrbitGauss.boxes`, `_private.OrbitGaussBox.0.FieldTarget.OrbitGauss.exists_goodBox`.
- `OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Gaussian.vertical._proof_1` is referenced by `_private.OrbitGaussBox.0.FieldTarget.OrbitGauss.exists_goodBox`.

</details>

<details>
<summary>13 · Primes.Hecke</summary>

`FieldTarget.LiuCylinder.conclusion` → `FieldTarget.LiuCylinder.line` → `FieldTarget.LiuImport.line` → `FieldTarget.LiuGrid.line_of_strip` → `FieldTarget.AxisLayer.right` → `OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.zeta_hasResidues` → `OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.hecke_hasResidues`

- `OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.hecke_residue` is referenced by `FieldTarget.OrbitAnalyticTurn.boundary`.

</details>

<details>
<summary>14 · Primes.Select.Dominance</summary>

`FieldTarget.LiuCylinder.conclusion` → `FieldTarget.LiuCylinder.line` → `FieldTarget.LiuImport.line` → `FieldTarget.LiuImport.strip` → `FieldTarget.LiuImport.top` → `FieldTarget.LiuGaussian.vanish` → `OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Selection.phase`

- `OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Selection.phase` is referenced by `FieldTarget.LiuDottie.change`, `FieldTarget.LiuDottie.widths`, `FieldTarget.LiuGaussian.vanish`, `FieldTarget.OrbitPhase.nonuniform`, `FieldTarget.OrbitPhase.sum_lower_bound`, `FieldTarget.OrbitPhase.weighted`, `_private.OrbitSignal.0.FieldTarget.OrbitPhase.ordinate`.
- `OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Selection.phase._proof_1` is referenced by `FieldTarget.LiuDottie.change`, `FieldTarget.LiuDottie.widths`, `FieldTarget.LiuGaussian.vanish`, `FieldTarget.OrbitLeader.linear_lead`, `FieldTarget.OrbitPhase.weighted`, `_private.OrbitLeader.0.FieldTarget.OrbitLeader.affine`, `_private.OrbitSignal.0.FieldTarget.OrbitPhase.ordinate`.
- `OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Selection.score` is referenced by `FieldTarget.LiuGaussian.vanish`, `FieldTarget.OrbitLeader.leading_score`, `FieldTarget.OrbitLeader.linear_lead`, `FieldTarget.OrbitPhase.nonuniform`, `FieldTarget.OrbitPhase.sum_lower_bound`, `_private.OrbitLeader.0.FieldTarget.OrbitLeader.affine`, `_private.OrbitSignal.0.FieldTarget.OrbitPhase.ordinate`.

</details>

<details>
<summary>15 · Primes.Zeta</summary>

`FieldTarget.LiuCylinder.conclusion` → `FieldTarget.LiuCylinder.line` → `FieldTarget.LiuImport.line` → `FieldTarget.LiuGrid.line_of_strip` → `FieldTarget.AxisLayer.right` → `OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.zeta_hasResidues`

- `OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.zeta_hasResidues` is referenced by `FieldTarget.AxisLayer.right`, `FieldTarget.OrbitAnalyticTurn.fixed`.

</details>

<details>
<summary>16 · Rational</summary>

`FieldTarget.LiuCylinder.conclusion` → `FieldTarget.LiuGrid.of_line` → `FieldTarget.LiuGrid.zeros` → `FieldTarget.LiuGrid.two_limits` → `FieldTarget.Prefix.precision` → `FieldTarget.Prefix.bound` → `OAI.NumberTheory.ExtendedRiemannHypothesis.dedekindZeta_rat`

- `OAI.NumberTheory.ExtendedRiemannHypothesis.dedekindZeta_rat` is referenced by `FieldTarget.Prefix.bound`, `FieldTarget.Series.calibrate`.
- `OAI.NumberTheory.ExtendedRiemannHypothesis.IsContinuation.meromorphicZeta_eq_riemannZeta` is referenced by `FieldTarget.LiuOneWeight.sign`.

</details>

<details>
<summary>17 · Rectangle</summary>

`FieldTarget.LiuCylinder.conclusion` → `FieldTarget.LiuCylinder.line` → `FieldTarget.LiuImport.line` → `FieldTarget.LiuImport.strip` → `FieldTarget.LiuImport.top` → `FieldTarget.LiuGaussian.vanish` → `OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Gaussian.GoodBox.lower` → `OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Gaussian.GoodBox.shift` → `OAI.NumberTheory.ExtendedRiemannHypothesis.Rectangle.verticalEdge`

This module is reached indirectly.

</details>

<details>
<summary>18 · Zeta.Continuation</summary>

`FieldTarget.LiuCylinder.conclusion` → `FieldTarget.LiuGrid.of_line` → `OAI.NumberTheory.ExtendedRiemannHypothesis.existsContinuation`

- `OAI.NumberTheory.ExtendedRiemannHypothesis.existsContinuation` is referenced by `FieldTarget.LiuGrid.line_of_strip`, `FieldTarget.LiuGrid.of_line`, `FieldTarget.LiuImport.top`, `FieldTarget.Prefix.ideal_approx`, `FieldTarget.Prefix.ideal_sum`, `FieldTarget.PrimePairs.RelativeERH.from_right`.

</details>

<details>
<summary>19 · Zeta.Reflection</summary>

`FieldTarget.LiuCylinder.conclusion` → `FieldTarget.LiuGrid.of_line` → `OAI.NumberTheory.ExtendedRiemannHypothesis.existsContinuation` → `OAI.NumberTheory.ExtendedRiemannHypothesis.hecke_reflect`

This module is reached indirectly.

</details>

<details>
<summary>20 · Zeta.Symmetry</summary>

`FieldTarget.LiuCylinder.conclusion` → `FieldTarget.LiuGrid.of_line` → `OAI.NumberTheory.ExtendedRiemannHypothesis.ReflectsZeros`

- `OAI.NumberTheory.ExtendedRiemannHypothesis.ReflectsZeros` is referenced by `FieldTarget.LiuGrid.line_of_strip`, `FieldTarget.LiuGrid.of_line`, `FieldTarget.LiuImport.top`, `FieldTarget.Prefix.ideal_approx`, `FieldTarget.Prefix.ideal_sum`, `FieldTarget.PrimePairs.RelativeERH.from_right`.

</details>

<details>
<summary>21 · Zeta.Trivial</summary>

`FieldTarget.LiuCylinder.conclusion` → `FieldTarget.LiuGrid.of_line` → `OAI.NumberTheory.ExtendedRiemannHypothesis.existsContinuation` → `OAI.NumberTheory.ExtendedRiemannHypothesis.exists_of_trivialL`

- `OAI.NumberTheory.ExtendedRiemannHypothesis.IsContinuation.meromorphicZeta_eq_L` is referenced by `FieldTarget.OrbitAnalyticTurn.boundary`.

</details>

<details>
<summary>22 · Zeta.Uniqueness</summary>

`FieldTarget.LiuCylinder.conclusion` → `FieldTarget.LiuGrid.of_line` → `OAI.NumberTheory.ExtendedRiemannHypothesis.existsContinuation` → `OAI.NumberTheory.ExtendedRiemannHypothesis.IsContinuation.meromorphicZeta_eq_L` → `OAI.NumberTheory.ExtendedRiemannHypothesis.IsContinuation.meromorphic_unique`

This module is reached indirectly.

</details>

<details>
<summary>23 · Arith.Adele.Defs</summary>

`FieldTarget.LiuCylinder.conclusion` → `FieldTarget.LiuGrid.of_line` → `OAI.NumberTheory.ExtendedRiemannHypothesis.existsContinuation` → `OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.instInv` → `OAI.NumberTheory.Transcendence.Arith.Place.subgroup`

This module is reached indirectly.

</details>

<details>
<summary>24 · Arith.Adele.Ideal</summary>

`FieldTarget.LiuCylinder.conclusion` → `FieldTarget.LiuGrid.of_line` → `OAI.NumberTheory.ExtendedRiemannHypothesis.existsContinuation` → `OAI.NumberTheory.Transcendence.Arith.Thesis.assemblyStepLTheory` → `OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.L_order_proof` → `OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.orderOf_pos` → `OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.finiteIndex_ker` → `OAI.NumberTheory.Transcendence.Arith.Idele.finiteIndex`

This module is reached indirectly.

</details>

<details>
<summary>25 · Arith.Adele.Ray</summary>

`FieldTarget.LiuCylinder.conclusion` → `FieldTarget.LiuGrid.of_line` → `OAI.NumberTheory.ExtendedRiemannHypothesis.existsContinuation` → `OAI.NumberTheory.ExtendedRiemannHypothesis.hecke_reflect` → `OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.test_standard` → `OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.eventually_unramified` → `OAI.NumberTheory.Transcendence.Arith.Idele.eventually_single_le`

This module is reached indirectly.

</details>

<details>
<summary>26 · Arith.Adelic.Defs</summary>

`FieldTarget.LiuCylinder.conclusion` → `FieldTarget.LiuCylinder.line` → `FieldTarget.LiuCylinder.bound_iff` → `FieldTarget.LiuCylinder.test_iff` → `FieldTarget.LiuCylinder.weight_eq` → `FieldTarget.LiuOneWeight.split_formula` → `OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.mass_one` → `OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.sum_weight_pPlaces` → `OAI.NumberTheory.Transcendence.Arith.Place.sum_weight_base` → `OAI.NumberTheory.Transcendence.Arith.instIsAlgClosedClosureAt`

This module is reached indirectly.

</details>

<details>
<summary>27 · Arith.Artin.AnalyticDedekind</summary>

`FieldTarget.LiuCylinder.conclusion` → `FieldTarget.LiuGrid.of_line` → `OAI.NumberTheory.ExtendedRiemannHypothesis.existsContinuation` → `OAI.NumberTheory.ExtendedRiemannHypothesis.exists_of_trivialL` → `OAI.NumberTheory.ExtendedRiemannHypothesis.trivialL_eq_dedekindZeta` → `OAI.NumberTheory.Transcendence.Artin.Dedekind.euler`

This module is reached indirectly.

</details>

<details>
<summary>28 · Arith.CFT.Char</summary>

`FieldTarget.LiuCylinder.conclusion` → `FieldTarget.LiuGrid.of_line` → `OAI.NumberTheory.ExtendedRiemannHypothesis.existsContinuation` → `OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.instInv` → `OAI.NumberTheory.Transcendence.Arith.CFT.Char`

This module is reached indirectly.

</details>

<details>
<summary>29 · Arith.CFT.Hecke</summary>

`FieldTarget.LiuCylinder.conclusion` → `FieldTarget.LiuGrid.of_line` → `OAI.NumberTheory.ExtendedRiemannHypothesis.existsContinuation` → `OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.instInv`

- `OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.instOne` is referenced by `FieldTarget.OrbitAnalyticTurn.boundary`.
- `OAI.NumberTheory.Transcendence.Arith.CFT.Hecke` is referenced by `FieldTarget.OrbitAnalyticTurn.boundary`.

</details>

<details>
<summary>30 · Arith.CFT.HeckeExt</summary>

`FieldTarget.LiuCylinder.conclusion` → `FieldTarget.LiuGrid.of_line` → `OAI.NumberTheory.ExtendedRiemannHypothesis.existsContinuation` → `OAI.NumberTheory.ExtendedRiemannHypothesis.hecke_reflect` → `OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.test_standard` → `OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.eventually_unramified`

This module is reached indirectly.

</details>

<details>
<summary>31 · Arith.CFT.HeckeFinite</summary>

`FieldTarget.LiuCylinder.conclusion` → `FieldTarget.LiuGrid.of_line` → `OAI.NumberTheory.ExtendedRiemannHypothesis.existsContinuation` → `OAI.NumberTheory.Transcendence.Arith.Thesis.assemblyStepLTheory` → `OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.L_order_proof` → `OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.orderOf_pos`

This module is reached indirectly.

</details>

<details>
<summary>32 · Arith.Local.Basic</summary>

`FieldTarget.LiuCylinder.conclusion` → `FieldTarget.LiuGrid.of_line` → `OAI.NumberTheory.ExtendedRiemannHypothesis.existsContinuation` → `OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.instInv` → `OAI.NumberTheory.Transcendence.Arith.Place.subgroup` → `OAI.NumberTheory.Transcendence.Arith.Place.subring` → `OAI.NumberTheory.Transcendence.Arith.Local.integers`

This module is reached indirectly.

</details>

<details>
<summary>33 · Arith.Place.Approx</summary>

`FieldTarget.LiuCylinder.conclusion` → `FieldTarget.LiuGrid.of_line` → `OAI.NumberTheory.ExtendedRiemannHypothesis.existsContinuation` → `OAI.NumberTheory.ExtendedRiemannHypothesis.hecke_reflect` → `OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.test_standard` → `OAI.NumberTheory.Transcendence.Arith.CFT.Char.test_unitTest` → `OAI.NumberTheory.Transcendence.Arith.Place.instProperSpaceCompletion`

This module is reached indirectly.

</details>

<details>
<summary>34 · Arith.Place.BaseField</summary>

`FieldTarget.LiuCylinder.conclusion` → `FieldTarget.LiuGrid.of_line` → `OAI.NumberTheory.ExtendedRiemannHypothesis.existsContinuation` → `OAI.NumberTheory.ExtendedRiemannHypothesis.hecke_reflect` → `OAI.NumberTheory.Transcendence.Arith.Thesis.Test.Z_fe` → `OAI.NumberTheory.Transcendence.Arith.Thesis.Tate.ZetaPair.completed_fe` → `OAI.NumberTheory.Transcendence.Arith.Thesis.Tate.exists_mc_ne` → `OAI.NumberTheory.Transcendence.Arith.Thesis.Tate.exists_exp` → `OAI.NumberTheory.Transcendence.Arith.Place.Infinity.sign`

This module is reached indirectly.

</details>

<details>
<summary>35 · Arith.Place.Below</summary>

`FieldTarget.LiuCylinder.conclusion` → `FieldTarget.LiuCylinder.line` → `FieldTarget.LiuImport.line` → `FieldTarget.LiuGrid.line_of_strip` → `FieldTarget.AxisLayer.right` → `OAI.NumberTheory.Transcendence.Arith.Prime.PIT.ones` → `OAI.NumberTheory.Transcendence.Arith.pPlaces`

- `OAI.NumberTheory.Transcendence.Arith.pPlaces` is referenced by `FieldTarget.OrbitAnalyticTurn.fixed`.

</details>

<details>
<summary>36 · Arith.Place.Defs</summary>

`FieldTarget.LiuCylinder.conclusion` → `FieldTarget.LiuGrid.of_line` → `OAI.NumberTheory.ExtendedRiemannHypothesis.existsContinuation` → `OAI.NumberTheory.Transcendence.Arith.FinPlace`

- `OAI.NumberTheory.Transcendence.Arith.FinPlace` is referenced by `FieldTarget.AxisLayer.right`, `FieldTarget.LiuCylinder.split_iff`, `FieldTarget.LiuOneWeight.rational_weight`, `FieldTarget.OrbitAnalyticTurn.boundary`, `FieldTarget.OrbitAnalyticTurn.fixed`.
- `OAI.NumberTheory.Transcendence.Arith.FinPlace.resPrime` is referenced by `FieldTarget.LiuCylinder.split_iff`, `FieldTarget.LiuOneWeight.rational_weight`.
- `OAI.NumberTheory.Transcendence.Arith.FinPlace.f` is referenced by `FieldTarget.OrbitAnalyticTurn.fixed`.
- `OAI.NumberTheory.Transcendence.Arith.FinPlace.place` is referenced by `FieldTarget.LiuOneWeight.rational_weight`.
- `OAI.NumberTheory.Transcendence.Arith.FinPlace.comap` is referenced by `FieldTarget.OrbitAnalyticTurn.fixed`.

</details>

<details>
<summary>37 · Arith.Place.Infinity</summary>

`FieldTarget.LiuCylinder.conclusion` → `FieldTarget.LiuGrid.of_line` → `OAI.NumberTheory.ExtendedRiemannHypothesis.existsContinuation` → `OAI.NumberTheory.ExtendedRiemannHypothesis.hecke_reflect` → `OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.test_standard` → `OAI.NumberTheory.Transcendence.Arith.Place.Infinity.instNormedAlgebraRealCompletionInf`

This module is reached indirectly.

</details>

<details>
<summary>38 · Arith.Place.Padic</summary>

`FieldTarget.LiuCylinder.conclusion` → `FieldTarget.LiuGrid.of_line` → `OAI.NumberTheory.ExtendedRiemannHypothesis.existsContinuation` → `OAI.NumberTheory.Transcendence.Arith.Thesis.assemblyStepLTheory` → `OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.L_order_proof` → `_private.OAI.NumberTheory.Transcendence.Arith.Thesis.Nonvanishing.0.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.cycle_neg` → `OAI.NumberTheory.Transcendence.Arith.PPlace.instNonempty`

This module is reached indirectly.

</details>

<details>
<summary>39 · Arith.Place.Product</summary>

`FieldTarget.LiuCylinder.conclusion` → `FieldTarget.LiuCylinder.line` → `FieldTarget.LiuCylinder.bound_iff` → `FieldTarget.LiuCylinder.test_iff` → `FieldTarget.LiuCylinder.weight_eq` → `FieldTarget.LiuOneWeight.split_formula` → `FieldTarget.LiuOneWeight.rational_weight` → `OAI.NumberTheory.Transcendence.Arith.Place.rat_deg`

- `OAI.NumberTheory.Transcendence.Arith.Place.rat_deg` is referenced by `FieldTarget.LiuOneWeight.rational_weight`.

</details>

<details>
<summary>40 · Arith.Place.Relative</summary>

`FieldTarget.LiuCylinder.conclusion` → `FieldTarget.LiuGrid.of_line` → `OAI.NumberTheory.ExtendedRiemannHypothesis.existsContinuation` → `OAI.NumberTheory.Transcendence.Arith.Thesis.assemblyStepLTheory` → `OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.den_ne` → `OAI.NumberTheory.Transcendence.Arith.FinPlace.uniformizer`

This module is reached indirectly.

</details>

<details>
<summary>41 · Arith.Place.RelativeLemmas</summary>

`FieldTarget.LiuCylinder.conclusion` → `FieldTarget.LiuGrid.of_line` → `OAI.NumberTheory.ExtendedRiemannHypothesis.existsContinuation` → `OAI.NumberTheory.Transcendence.Arith.Thesis.assemblyStepLTheory` → `OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.L_order_proof` → `OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.orderOf_pos` → `OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.finiteIndex_ker` → `OAI.NumberTheory.Transcendence.Arith.Idele.finiteIndex` → `OAI.NumberTheory.Transcendence.Arith.Idele.compact_reps` → `OAI.NumberTheory.Transcendence.Arith.Idele.ker_classMap` → `OAI.NumberTheory.Transcendence.Arith.Idele.ideal_diag` → `OAI.NumberTheory.Transcendence.Arith.FinPlace.ord_algebraUnits`

This module is reached indirectly.

</details>

<details>
<summary>42 · Arith.Place.Value</summary>

`FieldTarget.LiuCylinder.conclusion` → `FieldTarget.LiuGrid.of_line` → `OAI.NumberTheory.ExtendedRiemannHypothesis.existsContinuation` → `OAI.NumberTheory.ExtendedRiemannHypothesis.hecke_reflect` → `OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.test_standard` → `OAI.NumberTheory.Transcendence.Arith.Place.eventually_iff_fin`

This module is reached indirectly.

</details>

<details>
<summary>43 · Arith.Prime.PrimeIdeal</summary>

`FieldTarget.LiuCylinder.conclusion` → `FieldTarget.LiuCylinder.line` → `FieldTarget.LiuImport.line` → `FieldTarget.LiuGrid.line_of_strip` → `FieldTarget.AxisLayer.right` → `OAI.NumberTheory.Transcendence.Arith.Prime.PIT.ones`

- `OAI.NumberTheory.Transcendence.Arith.Prime.PIT.ones` is referenced by `FieldTarget.AxisLayer.right`, `FieldTarget.OrbitAnalyticTurn.fixed`.

</details>

<details>
<summary>44 · Arith.Prime.Summable</summary>

`FieldTarget.LiuCylinder.conclusion` → `FieldTarget.LiuGrid.of_line` → `OAI.NumberTheory.ExtendedRiemannHypothesis.existsContinuation` → `OAI.NumberTheory.Transcendence.Arith.Thesis.assemblyStepLTheory` → `OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.L_ne_proof` → `_private.OAI.NumberTheory.Transcendence.Arith.Thesis.Continuation.0.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.euler_exists` → `OAI.NumberTheory.Transcendence.Arith.FinPlace.summable_absNorm`

This module is reached indirectly.

</details>

<details>
<summary>45 · Arith.RingOfIntegers</summary>

`FieldTarget.LiuCylinder.conclusion` → `FieldTarget.LiuCylinder.line` → `FieldTarget.LiuImport.line` → `FieldTarget.LiuImport.strip` → `FieldTarget.LiuImport.top` → `FieldTarget.LiuOneWeight.analytic` → `FieldTarget.OrbitAnalyticTurn.identity` → `FieldTarget.OrbitAnalyticTurn.fixed` → `OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.IsFrob.fixes_iff` → `OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_oAI`

This module is reached indirectly.

</details>

<details>
<summary>46 · Arith.Thesis.Continuation</summary>

`FieldTarget.LiuCylinder.conclusion` → `FieldTarget.LiuGrid.of_line` → `OAI.NumberTheory.ExtendedRiemannHypothesis.existsContinuation` → `OAI.NumberTheory.ExtendedRiemannHypothesis.hecke_reflect` → `OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.L_eq_arch_mul_Z`

This module is reached indirectly.

</details>

<details>
<summary>47 · Arith.Thesis.Fourier</summary>

`FieldTarget.LiuCylinder.conclusion` → `FieldTarget.LiuGrid.of_line` → `OAI.NumberTheory.ExtendedRiemannHypothesis.existsContinuation` → `OAI.NumberTheory.ExtendedRiemannHypothesis.hecke_reflect` → `OAI.NumberTheory.Transcendence.Arith.Thesis.Test.hat`

This module is reached indirectly.

</details>

<details>
<summary>48 · Arith.Thesis.FourierSeries</summary>

`FieldTarget.LiuCylinder.conclusion` → `FieldTarget.LiuGrid.of_line` → `OAI.NumberTheory.ExtendedRiemannHypothesis.existsContinuation` → `OAI.NumberTheory.ExtendedRiemannHypothesis.hecke_reflect` → `OAI.NumberTheory.Transcendence.Arith.Thesis.Test.Z_fe` → `OAI.NumberTheory.Transcendence.Arith.Thesis.Test.zetaPair` → `OAI.NumberTheory.Transcendence.Arith.Thesis.Test.thetaStar_pair` → `OAI.NumberTheory.Transcendence.Arith.Thesis.poisson_theta` → `OAI.NumberTheory.Transcendence.Arith.Thesis.poisson` → `OAI.NumberTheory.Transcendence.Arith.Thesis.traceSum_hat` → `OAI.NumberTheory.Transcendence.Arith.Thesis.quotient_series`

This module is reached indirectly.

</details>

<details>
<summary>49 · Arith.Thesis.Functional</summary>

`FieldTarget.LiuCylinder.conclusion` → `FieldTarget.LiuGrid.of_line` → `OAI.NumberTheory.ExtendedRiemannHypothesis.existsContinuation` → `OAI.NumberTheory.ExtendedRiemannHypothesis.hecke_reflect` → `OAI.NumberTheory.Transcendence.Arith.Thesis.Test.Z_fe` → `OAI.NumberTheory.Transcendence.Arith.Thesis.Tate.ZetaPair.completed_fe`

This module is reached indirectly.

</details>

<details>
<summary>50 · Arith.Thesis.Global</summary>

`FieldTarget.LiuCylinder.conclusion` → `FieldTarget.LiuGrid.of_line` → `OAI.NumberTheory.ExtendedRiemannHypothesis.existsContinuation` → `OAI.NumberTheory.ExtendedRiemannHypothesis.hecke_reflect` → `OAI.NumberTheory.Transcendence.Arith.Thesis.hat`

This module is reached indirectly.

</details>

<details>
<summary>51 · Arith.Thesis.Growth</summary>

`FieldTarget.LiuCylinder.conclusion` → `FieldTarget.LiuGrid.of_line` → `OAI.NumberTheory.ExtendedRiemannHypothesis.existsContinuation` → `OAI.NumberTheory.ExtendedRiemannHypothesis.hecke_reflect` → `_private.OAI.NumberTheory.ExtendedRiemannHypothesis.Zeta.Reflection.0.OAI.NumberTheory.ExtendedRiemannHypothesis.zero_of_standard` → `OAI.NumberTheory.Transcendence.Arith.Thesis.Test.Z_hasProd` → `OAI.NumberTheory.Transcendence.Arith.Thesis.Test.unfolded` → `OAI.NumberTheory.Transcendence.Arith.Thesis.multipliable_of_bound`

This module is reached indirectly.

</details>

<details>
<summary>52 · Arith.Thesis.Integration</summary>

`FieldTarget.LiuCylinder.conclusion` → `FieldTarget.LiuGrid.of_line` → `OAI.NumberTheory.ExtendedRiemannHypothesis.existsContinuation` → `OAI.NumberTheory.ExtendedRiemannHypothesis.hecke_reflect` → `_private.OAI.NumberTheory.ExtendedRiemannHypothesis.Zeta.Reflection.0.OAI.NumberTheory.ExtendedRiemannHypothesis.zero_of_standard` → `OAI.NumberTheory.Transcendence.Arith.Thesis.Test.Z_hasProd` → `OAI.NumberTheory.Transcendence.Arith.Thesis.Test.unfolded` → `OAI.NumberTheory.Transcendence.Arith.RProd.Projective.integral`

This module is reached indirectly.

</details>

<details>
<summary>53 · Arith.Thesis.L</summary>

`FieldTarget.LiuCylinder.conclusion` → `FieldTarget.LiuGrid.of_line` → `OAI.NumberTheory.ExtendedRiemannHypothesis.existsContinuation` → `OAI.NumberTheory.Transcendence.Arith.Thesis.LTheory`

- `OAI.NumberTheory.Transcendence.Arith.Thesis.LTheory` is referenced by `FieldTarget.OrbitAnalyticTurn.boundary`.
- `OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.L` is referenced by `FieldTarget.OrbitAnalyticTurn.boundary`.

</details>

<details>
<summary>54 · Arith.Thesis.LTheory</summary>

`FieldTarget.LiuCylinder.conclusion` → `FieldTarget.LiuGrid.of_line` → `OAI.NumberTheory.ExtendedRiemannHypothesis.existsContinuation` → `OAI.NumberTheory.Transcendence.Arith.Thesis.assemblyStepLTheory`

- `OAI.NumberTheory.Transcendence.Arith.Thesis.assemblyStepLTheory` is referenced by `FieldTarget.OrbitAnalyticTurn.boundary`.

</details>

<details>
<summary>55 · Arith.Thesis.Local</summary>

`FieldTarget.LiuCylinder.conclusion` → `FieldTarget.LiuGrid.of_line` → `OAI.NumberTheory.ExtendedRiemannHypothesis.existsContinuation` → `OAI.NumberTheory.ExtendedRiemannHypothesis.hecke_reflect` → `OAI.NumberTheory.Transcendence.Arith.Thesis.hat` → `OAI.NumberTheory.Transcendence.Arith.Place.fourier`

This module is reached indirectly.

</details>

<details>
<summary>56 · Arith.Thesis.LocalHaar</summary>

`FieldTarget.LiuCylinder.conclusion` → `FieldTarget.LiuGrid.of_line` → `OAI.NumberTheory.ExtendedRiemannHypothesis.existsContinuation` → `OAI.NumberTheory.ExtendedRiemannHypothesis.hecke_reflect` → `_private.OAI.NumberTheory.ExtendedRiemannHypothesis.Zeta.Reflection.0.OAI.NumberTheory.ExtendedRiemannHypothesis.zero_of_standard` → `_private.OAI.NumberTheory.ExtendedRiemannHypothesis.Zeta.Reflection.0.OAI.NumberTheory.ExtendedRiemannHypothesis.analytic_localZeta` → `OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.localZeta_integrable` → `OAI.NumberTheory.Transcendence.Arith.Place.Test.integrable_mul_power`

This module is reached indirectly.

</details>

<details>
<summary>57 · Arith.Thesis.Measure</summary>

`FieldTarget.LiuCylinder.conclusion` → `FieldTarget.LiuGrid.of_line` → `OAI.NumberTheory.ExtendedRiemannHypothesis.existsContinuation` → `OAI.NumberTheory.ExtendedRiemannHypothesis.hecke_reflect` → `OAI.NumberTheory.Transcendence.Arith.Thesis.Test.Z_fe` → `OAI.NumberTheory.Transcendence.Arith.Thesis.Tate.ZetaPair.completed_fe` → `OAI.NumberTheory.Transcendence.Arith.Thesis.Tate.Pair.center_zeta` → `OAI.NumberTheory.Transcendence.Arith.Idele.Periodic.invert`

This module is reached indirectly.

</details>

<details>
<summary>58 · Arith.Thesis.Mellin</summary>

`FieldTarget.LiuCylinder.conclusion` → `FieldTarget.LiuGrid.of_line` → `OAI.NumberTheory.ExtendedRiemannHypothesis.existsContinuation` → `OAI.NumberTheory.Transcendence.Arith.Thesis.assemblyStepLTheory` → `OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.den_ne`

This module is reached indirectly.

</details>

<details>
<summary>59 · Arith.Thesis.Mero</summary>

`FieldTarget.LiuCylinder.conclusion` → `FieldTarget.LiuGrid.of_line` → `OAI.NumberTheory.ExtendedRiemannHypothesis.existsContinuation` → `OAI.NumberTheory.ExtendedRiemannHypothesis.IsContinuation.meromorphicZeta_eq_L` → `OAI.NumberTheory.Transcendence.Arith.Thesis.mero_eval`

This module is reached indirectly.

</details>

<details>
<summary>60 · Arith.Thesis.Nonvanishing</summary>

`FieldTarget.LiuCylinder.conclusion` → `FieldTarget.LiuGrid.of_line` → `OAI.NumberTheory.ExtendedRiemannHypothesis.existsContinuation` → `OAI.NumberTheory.Transcendence.Arith.Thesis.assemblyStepLTheory` → `OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.L_order_proof`

This module is reached indirectly.

</details>

<details>
<summary>61 · Arith.Thesis.Poisson</summary>

`FieldTarget.LiuCylinder.conclusion` → `FieldTarget.LiuGrid.of_line` → `OAI.NumberTheory.ExtendedRiemannHypothesis.existsContinuation` → `OAI.NumberTheory.ExtendedRiemannHypothesis.hecke_reflect` → `OAI.NumberTheory.Transcendence.Arith.Thesis.Test.Z_fe` → `OAI.NumberTheory.Transcendence.Arith.Thesis.Test.zetaPair` → `OAI.NumberTheory.Transcendence.Arith.Thesis.Test.thetaStar_pair` → `OAI.NumberTheory.Transcendence.Arith.Thesis.poisson_theta`

This module is reached indirectly.

</details>

<details>
<summary>62 · Arith.Thesis.Positive</summary>

`FieldTarget.LiuCylinder.conclusion` → `FieldTarget.LiuGrid.of_line` → `OAI.NumberTheory.ExtendedRiemannHypothesis.existsContinuation` → `OAI.NumberTheory.Transcendence.Arith.Thesis.assemblyStepLTheory` → `OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.L_order_proof` → `_private.OAI.NumberTheory.Transcendence.Arith.Thesis.Nonvanishing.0.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.cycle_neg` → `_private.OAI.NumberTheory.Transcendence.Arith.Thesis.Nonvanishing.0.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.cycle_order` → `OAI.NumberTheory.Transcendence.Arith.Thesis.Landau.Ray`

This module is reached indirectly.

</details>

<details>
<summary>63 · Arith.Thesis.Psi</summary>

`FieldTarget.LiuCylinder.conclusion` → `FieldTarget.LiuGrid.of_line` → `OAI.NumberTheory.ExtendedRiemannHypothesis.existsContinuation` → `OAI.NumberTheory.ExtendedRiemannHypothesis.hecke_reflect` → `_private.OAI.NumberTheory.ExtendedRiemannHypothesis.Zeta.Reflection.0.OAI.NumberTheory.ExtendedRiemannHypothesis.zero_of_standard` → `OAI.NumberTheory.Transcendence.Arith.Thesis.outside_finset`

This module is reached indirectly.

</details>

<details>
<summary>64 · Arith.Thesis.Spec</summary>

`FieldTarget.LiuCylinder.conclusion` → `FieldTarget.LiuGrid.of_line` → `OAI.NumberTheory.ExtendedRiemannHypothesis.existsContinuation` → `OAI.NumberTheory.ExtendedRiemannHypothesis.hecke_reflect` → `OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.L_eq_arch_mul_Z` → `_private.OAI.NumberTheory.Transcendence.Arith.Thesis.Continuation.0.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.isL_empty_and_eq` → `OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.standard_product` → `OAI.NumberTheory.Transcendence.Arith.Thesis.hasProd_places`

This module is reached indirectly.

</details>

<details>
<summary>65 · Arith.Thesis.Standard</summary>

`FieldTarget.LiuCylinder.conclusion` → `FieldTarget.LiuGrid.of_line` → `OAI.NumberTheory.ExtendedRiemannHypothesis.existsContinuation` → `OAI.NumberTheory.ExtendedRiemannHypothesis.hecke_reflect` → `OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.invArch`

This module is reached indirectly.

</details>

<details>
<summary>66 · Arith.Thesis.Unfold</summary>

`FieldTarget.LiuCylinder.conclusion` → `FieldTarget.LiuGrid.of_line` → `OAI.NumberTheory.ExtendedRiemannHypothesis.existsContinuation` → `OAI.NumberTheory.ExtendedRiemannHypothesis.hecke_reflect` → `OAI.NumberTheory.Transcendence.Arith.Thesis.Test.Z_fe` → `OAI.NumberTheory.Transcendence.Arith.Thesis.Tate.ZetaPair.completed_fe` → `OAI.NumberTheory.Transcendence.Arith.Thesis.Tate.Pair.center_zeta` → `OAI.NumberTheory.Transcendence.Arith.Idele.Periodic.invert` → `OAI.NumberTheory.Transcendence.Arith.Thesis.invert`

This module is reached indirectly.

</details>

<details>
<summary>67 · Arith.Thesis.Zeta</summary>

`FieldTarget.LiuCylinder.conclusion` → `FieldTarget.LiuGrid.of_line` → `OAI.NumberTheory.ExtendedRiemannHypothesis.existsContinuation` → `OAI.NumberTheory.ExtendedRiemannHypothesis.hecke_reflect` → `OAI.NumberTheory.Transcendence.Arith.Thesis.Test.Z_fe`

This module is reached indirectly.

</details>

<details>
<summary>68 · Basic</summary>

`FieldTarget.LiuCylinder.conclusion` → `FieldTarget.LiuGrid.of_line` → `OAI.NumberTheory.ExtendedRiemannHypothesis.existsContinuation` → `OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.instInv` → `OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.instInv._proof_1` → `OAI.NumberTheory.Transcendence.qbar`

This module is reached indirectly.

</details>

<details>
<summary>69 · MatrixApprox.Defs</summary>

`FieldTarget.LiuCylinder.conclusion` → `FieldTarget.LiuGrid.of_line` → `FieldTarget.LiuGrid.zeros` → `FieldTarget.LiuGrid.two_limits` → `FieldTarget.FiniteGrid.limit_eq` → `FieldTarget.FiniteGrid.convergence` → `FieldTarget.FiniteGrid.disk` → `FieldTarget.FiniteGrid.polynomial_error` → `FieldTarget.FiniteGrid.coefficient_error` → `FieldTarget.FiniteGrid.inverse_entry` → `OAI.NumberTheory.Transcendence.Grid.small_vandermonde_inv` → `OAI.NumberTheory.Transcendence.MatrixApprox.MatSmall`

This module is reached indirectly.

</details>

<details>
<summary>70 · MixedTate.Rankin.Domain</summary>

`FieldTarget.LiuCylinder.conclusion` → `FieldTarget.LiuGrid.of_line` → `OAI.NumberTheory.ExtendedRiemannHypothesis.existsContinuation` → `OAI.NumberTheory.ExtendedRiemannHypothesis.hecke_reflect` → `OAI.NumberTheory.Transcendence.Arith.Thesis.Test.Z_fe` → `OAI.NumberTheory.Transcendence.Arith.Thesis.Tate.ZetaPair.completed_fe` → `OAI.NumberTheory.Transcendence.Arith.Thesis.Tate.Pair.center_zeta` → `OAI.NumberTheory.Transcendence.Arith.Idele.Periodic.invert` → `OAI.NumberTheory.Transcendence.Arith.Idele.domain` → `OAI.NumberTheory.Transcendence.Arith.Thesis.tile` → `OAI.NumberTheory.Transcendence.MixedTate.Rankin.exact_tile`

This module is reached indirectly.

</details>

<details>
<summary>71 · PeriodRelations.Frobenius.CharacterSums</summary>

`FieldTarget.LiuCylinder.conclusion` → `FieldTarget.LiuCylinder.line` → `FieldTarget.LiuImport.line` → `FieldTarget.LiuGrid.line_of_strip` → `FieldTarget.AxisLayer.right` → `OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.zeta_hasResidues` → `OAI.NumberTheory.Transcendence.PeriodRelations.Frobenius.CharacterSums.weight`

This module is reached indirectly.

</details>

<details>
<summary>72 · Shared.Grid.Vandermonde</summary>

`FieldTarget.LiuCylinder.conclusion` → `FieldTarget.LiuGrid.of_line` → `FieldTarget.LiuGrid.zeros` → `FieldTarget.LiuGrid.two_limits` → `FieldTarget.FiniteGrid.limit_eq` → `FieldTarget.FiniteGrid.convergence` → `FieldTarget.FiniteGrid.disk` → `FieldTarget.FiniteGrid.polynomial_error` → `FieldTarget.FiniteGrid.coefficient_error` → `FieldTarget.FiniteGrid.inverse_entry` → `OAI.NumberTheory.Transcendence.Grid.small_vandermonde_inv`

- `OAI.NumberTheory.Transcendence.Grid.small_vandermonde_inv` is referenced by `FieldTarget.FiniteGrid.inverse_entry`.
- `OAI.NumberTheory.Transcendence.Grid.Tame` is referenced by `FieldTarget.FiniteGrid.tame`.
- `OAI.NumberTheory.Transcendence.Grid.Tame.mk` is referenced by `FieldTarget.FiniteGrid.tame`.

</details>

<details>
<summary>73 · Shared.Wave</summary>

`FieldTarget.LiuCylinder.conclusion` → `FieldTarget.LiuGrid.of_line` → `OAI.NumberTheory.ExtendedRiemannHypothesis.existsContinuation` → `OAI.NumberTheory.ExtendedRiemannHypothesis.hecke_reflect` → `OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.test_standard` → `OAI.NumberTheory.Transcendence.Wave.schwartz`

This module is reached indirectly.

</details>
