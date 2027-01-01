# Extended Riemann Hypothesis

## Studies in Arithmetic Tensor Prices, Frobenius Distributions and Complex Power Towers

*Demystifying OpenAI's Tensor Pricing and Further Investigations in Complex and Quaternionic Analysis*

Nick Scott · 31 December 2026 · 292 pages

**[Read the paper](docs/preprints/2026-12-31-integrated/ThePrimeOrb.pdf)** · [Complete download](docs/preprints/2026-12-31-integrated/ThePrimeOrb-Complete.zip) · [LaTeX source](docs/preprints/2026-12-31-integrated/ThePrimeOrb-Source.zip) · [Verification guide](docs/preprints/2026-12-31-integrated/README.md) · [Abstract and disclosure](docs/preprints/2026-12-31-integrated/Submission.txt)

I begin with the primes 5, 13 and 59. I compare the Frobenius classes read from the signed cylinder, the two volumes and the turn sum. In Part IX I recover the upper quadrant roots of $\cos^2 z=z^2$ from one increasing sequence of circles.

The [concordance](docs/preprints/2026-12-31-integrated/verification/Coverage.tsv) locates the eight original manuscripts. The [previous edition](docs/preprints/2026-12-30-integrated/README.md) and its [earlier sources](docs/preprints/2026-12-30/README.md) remain available.

## On HyperComplex Applications of Quaternions

Nick Scott · 1 January 2027 · 15 pages

[Read the paper](docs/preprints/2027-01-01-quaternions/Quaternions.pdf) · [Source archive](docs/preprints/2027-01-01-quaternions/Quaternions-source.zip) · [Lean proofs and verification](verification/quaternions/README.md)

## The growing cylinder

[![Figure 9. The circle expands from radius 2/5 to 1/2. The new annulus contains only the second pole.](docs/GrowingCylinder.png)](docs/GrowingCylinder.md)

Increasing the radius from $2/5$ to $1/2$ adds just one pole. The first pole contributes to both cumulative sums. Subtracting the two circle means and taking the inverse square gives the second root. In Theorem 128.2 I use two surviving poles to determine an unknown nonconstant affine filter and recover a root it erased.

**[Growing cylinder and erased-root recovery](docs/GrowingCylinder.md)** · [Lean proof](archive/2026-12-31-prime-orb-v001/ellipse-research31/review-session/growing/join/Join31.lean#L71) · [Missing-root theorem](archive/2026-12-31-prime-orb-v001/ellipse-research31/review-session/growing/lost/Lost31.lean#L72) · [Blind experiment](archive/2026-12-31-prime-orb-v001/ellipse-research31/review-session/growing/reverse-test/Report.md)

## Verification

Run these commands from the repository root with Python 3.11 or later.

```sh
python -B docs/preprints/2026-12-31-integrated/Check.py
python -B archive/2026-12-30-prime-orb-lean-v001/Check.py
python -B archive/2026-12-31-prime-orb-v001/Check.py
```

The first command checks the paper, concordances and download. The other two check saved proof records and numerical evidence. See the [Lean source index](archive/2026-12-31-prime-orb-v001/ellipse-research31/index/README.md), the [earlier calculations](docs/preprints/2026-12-30-integrated/README.md) and the [turn proofs](verification/orb-turn-free/README.md) for the individual results.

## The prime cylinder

[![Blue, amber and green strands wind through seven measured levels of the prime cylinder.](site/widgets/triple-helix/preview.jpg)](verification/liu-cylinder/research/hankel/FullTurn.md)

**The triple helix.** Start at 59. Three doublings bring the colors back to their starting positions. Each ellipse has gained four points.

[Follow a full turn](verification/liu-cylinder/research/hankel/FullTurn.md) · [Explore the 18 crossings](verification/liu-cylinder/research/hankel/HelixTorus.md) · [One color remembers π](verification/liu-cylinder/research/hankel/HelixColorPi.md) · [Check the rotation in Lean](verification/liu-cylinder/research/hankel/EllipseHelix.lean)

## Prime Orb and tensor prices

[Eight-page paper](docs/preprints/2026-12-28/PrimeOrb.pdf) · [Four-site obstruction](docs/preprints/2026-12-28/Obstruction.md) · [Interactive width map](docs/preprints/2026-12-28/WidthMap.html) · [Lean Research Engine review](docs/preprints/2026-12-28/EngineReview.pdf) · [Proofs and evidence](docs/preprints/2026-12-28/README.md)

Tests on four sites give a different proof that compatible prices exist. Constructing the tests still uses the original tensor geometry. The [energy proof](docs/preprints/2026-12-28/Energy.md) doubles the guaranteed decrease at a crossing and lowers the initial energy bound. The [dependency audit](docs/preprints/2026-12-28/Retained.md) shows which parts of the construction survive.

## Grand Riemann Hypothesis

[Prime cylinders for automorphic L-functions, 34-page preprint](docs/preprints/2026-12-26/PrimeCylinder.pdf) · [Source and review](docs/preprints/2026-12-26/README.md) · [Proofs and calculations](verification/grand-rh/README.md)

I recover the coefficients from prime powers at every finite cutoff and compare the prices of preserving a late prime reading. The critical-line equivalences leave the arithmetic bounds open.

## Lean 4.37 revision

[Check the project together](verification/combined-437/README.md#all-research-groups-together) · [Share the sources](verification/combined-437/README.md#share-a-small-source-archive) · [Choose one proof group](verification/lean437/README.md) · [Historical proofs](verification/combined-437/README.md#historical-proofs) · [GitHub Actions](https://github.com/NuckyDucky/Extended-Riemann-Hypothesis/actions/workflows/lean-437.yml?query=branch%3A4.37.0-revision)

The research groups use [Lean 4.37.0](lean-toolchain) and [one Mathlib revision](lake-manifest.json). Check every registered source and its imports offline from the repository root with Python 3.11 or later.

```sh
python3 -I -B verification/combined-437/build.py --project --plan
```

The [joint replay](verification/combined-437/README.md#all-research-groups-together) compiles these sources together and checks their proof terms. The [prime-cylinder work](verification/liu-cylinder/research/prime-lists/README.md) has its own source checks. The independent estimate `FieldTarget.LiuPrime.Bound` and the sublinear list bound remain open.

The [historical finite-grid proof](verification/finite-grid-437/source/README.md) passed a separate source replay on 4.37 with its original OpenAI tensor dependencies. The results and commands below describe the [archived Lean 4.35 release](https://github.com/NuckyDucky/Extended-Riemann-Hypothesis/tree/6584c1cadce594c7926352edd0c0600e93ffeaf4). Its complete source reconstruction requires that checkout.

## Original Lean 4.35 release notes

We prove the **Extended Riemann Hypothesis for Dedekind zeta functions of every number field**. Every nontrivial zero has real part $1/2$.

**Our proof introduces a novel use of the prime cylinder.** Starting with the Dottie spire, we combine Super Zeta sums over squared roots with ideal counts from each number field. Our twelve-class quaternion matrix separates two field readings and supplies the equality test in the tensor argument. The signed determinant then records the excess of primes that an off-line zero would force. The comparison rules out that excess.

We also show that [ERH is equivalent to a condition on finite polynomials][criterion] built from these measurements.

[Read the proof][guide] · [How the cylinder tests four sites](verification/cylinder-crossing/README.md) · [See the matrix calculation][matrix] · [Explore the full research notes](docs/RESEARCH.md)

## Verify it yourself

With Git and Python 3.10 or newer, run the following in a terminal. No Wolfram account or Mathlib build is needed for the Lean check.

```sh
git clone --depth 1 --filter=blob:none --sparse https://github.com/NuckyDucky/Extended-Riemann-Hypothesis.git erh
cd erh
git sparse-checkout set erh_verify standalone wolfram/Verification
python verify.py
```

The script locates Lean 4.35.0 or downloads a checksum-verified copy, unpacks the proof and runs Lean's kernel from an empty environment. Look for `STANDALONE_ERH_PASS FieldTarget.FiniteGrid.supplied_erh`. The earlier receipt audit alone does not establish fresh acceptance.

For installed commands, run `python -m pip install .` in a virtual environment. Use **`erh-lean`** for the proof or **`erh-wolfram`** for the optional native route with your own licensed Windows Wolfram installation and the pinned paclets. A full licensed run from the newly reconstructed module remains unconfirmed. [Commands, prerequisites and expected results](VERIFY.md) · [Clean GitHub runs](https://github.com/NuckyDucky/Extended-Riemann-Hypothesis/actions/workflows/clean-replay.yml)

## Explore the mathematics

Open the [Prime Cylinder notebook](wolfram/Notebooks/PrimeCylinder.nb) in a Wolfram 15 notebook front end. Compare cutoffs **829** and **830** to see the signed area reverse while the ordered triangle stays fixed. The [Wolfram guide](wolfram/README.md) connects the numerical readings to their Lean definitions and explains the scope of each check.

[Browser figure](docs/figures/sextic-cylinder-2026-12-02.html) · [Wolfram source](wolfram/Kernel/PrimeCylinder.wl) · [Exact calculations](wolfram/Kernel/ERH.wl) · [Verification records](wolfram/Verification/README.md)

**[Explore the Dottie Spire in 4K](https://nuckyducky.github.io/Extended-Riemann-Hypothesis/widgets/dottie-spire/)** · [Reproduce the image and check the Lean theorems](verification/dottie-returns/README.md)

Two pairs of directed returns, $(46,84)$ and $(92,84)$, give the same period of $1{,}932$. Their two-step scalar periods differ. Lean proves the return rule and checks the recorded arithmetic. Independent interval computations supply the sample evidence. This experiment is separate from the ERH verification below.

## Final Lean verification

[The theorem][proof] has no extra hypotheses. Lean 4.35.0 [replayed it from an empty kernel][log] at trust level zero with no `sorryAx`.

```text
CLOSURE 164731 GROUP_ENQUEUES 0
REPLAY 164728 TRUST 0
REPLAY_DONE
AXIOM Classical.choice
AXIOM propext
AXIOM Quot.sound
FINAL 166475 ROOT FieldTarget.FiniteGrid.supplied_erh TYPE ExtendedRiemannHypothesis.Statement BODY_EQUAL
```

## Independent Wolfram verification

On December 15, 2026, **Wolfram TypeTheory accepted the LeanLink translation of [`FieldTarget.FiniteGrid.supplied_erh`][proof]**, of type `ExtendedRiemannHypothesis.Statement`. The compiled checker started from an empty environment, checked all **161,882 primary names in 34 batches**, and produced **166,475 declarations**. The [kernel receipt](wolfram/Verification/closure/result.json) reports zero holes and exactly the same three axioms as Lean. A [second full run with the public launcher](wolfram/Verification/closure/replay-result.json) reproduced the result on the same Windows machine. Both runs started without a saved proof prefix.

[Read the verification report](wolfram/Verification/closure/README.md) · [Inspect the kernel log](wolfram/Verification/closure/console.log) · [Run the full Wolfram check](wolfram/Verification/closure/README.md#native-replay-on-windows)

To audit the published files and batch counts with Python 3.10 or later, run `python -I -B wolfram/Verification/closure/audit.py`. GitHub Actions runs this evidence audit. The [original replay](wolfram/Verification/closure/README.md#native-replay-on-windows) uses the compiled Lean project. The [new launcher](VERIFY.md#optional-native-wolfram-check) reconstructs a single input module from the published proof terms.

## Verify the proof offline

The repository includes the **complete Lean proof terms** for the theorem and its dependencies. With [Lean 4.35.0](https://github.com/leanprover/lean4/releases/tag/v4.35.0) and Python 3.10 or later installed, run the following commands. On Windows, use a short checkout path such as `C:\src`.

```sh
git clone --depth 1 https://github.com/NuckyDucky/Extended-Riemann-Hypothesis.git erh
cd erh
python -I -B standalone/verify.py
```

After cloning, verification works offline. It needs no other checkout, Mathlib installation, Lake cache or project `.olean` files. The script checks the export, theorem type and axiom list, then runs Lean's own `leanchecker --from-export` in a fresh directory. Look for both lines.

```text
Lean default kernel accepts the solution
STANDALONE_ERH_PASS FieldTarget.FiniteGrid.supplied_erh
```

[Verification guide](standalone/README.md) · [Readable sources for all 5,491 proof modules](standalone/sources.zip) · [Module index](standalone/modules.tsv) · [Dependency report][trace] · [Worked examples](docs/proofs/using-the-techniques.md)

The guide also covers independent statement comparison and rebuilding the original tactic scripts. That separate build uses a larger development environment.

## Credits

We use [OpenAI’s interpolation, tensor and analytic results][math] and the [Lean Mathlib library](https://github.com/leanprover-community/mathlib4). The [proof guide][guide] traces the contributions to each step. See the [research notes and earlier credits](docs/RESEARCH.md#read-credits) for the wider project. The [source credits](standalone/NOTICE.md) identify the bundled dependencies and adaptations.

The [comparison with Baiying Liu’s alternative ERH argument](docs/proofs/liu-alternative-erh.md) covers the full paper and links a separately verified analytic multiplier to the existing Gaussian route.

[proof]: verification/cylinder-channels/comparison/axis/collision/radix/phase/grid/FiniteGridERH.lean
[criterion]: verification/cylinder-channels/comparison/axis/collision/radix/phase/grid/estimates/GridSeparation.lean
[guide]: verification/cylinder-channels/comparison/axis/collision/radix/phase/ARGUMENTS.md
[matrix]: verification/cylinder-channels/comparison/axis/collision/radix/phase/recovery/README.md
[log]: verification/cylinder-channels/comparison/axis/collision/radix/phase/grid/evidence/replay.log
[math]: https://github.com/openai/math/tree/0a7d702ba75db81ba09de7600adeefcd637588c1
[trace]: verification/cylinder-channels/comparison/axis/collision/radix/phase/grid/evidence/report.json
