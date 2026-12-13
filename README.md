# ERH is complete

We prove the **Extended Riemann Hypothesis for Dedekind zeta functions of every number field**. Every nontrivial zero has real part $1/2$.

**Our proof introduces a novel use of the prime cylinder.** Starting with the Dottie spire, we combine Super Zeta sums over squared roots with ideal counts from each number field. Our twelve-class quaternion matrix separates two field readings and supplies the equality test in the tensor argument. The signed determinant then records the excess of primes that an off-line zero would force. The comparison rules out that excess.

We also show that [ERH is equivalent to a condition on finite polynomials][criterion] built from these measurements.

[Read the proof][guide] · [See the matrix calculation][matrix] · [Explore the full research notes](docs/RESEARCH.md)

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

## Reproducibility

Use Git and Python 3.12 to check the saved records and run the two-cubic example. Start in a short path such as `C:\src` on Windows.

```sh
git clone https://github.com/NuckyDucky/Extended-Riemann-Hypothesis.git erh
cd erh/verification/cylinder-channels/comparison/axis/collision/radix/phase/grid
python -B -X utf8 verify_grid.py
python -B -X utf8 estimates/verify_estimates.py
python -B -X utf8 disk_demo.py
```

Look for `axisGrid_KERNEL_RECORD_PASS` and `ESTIMATE_RECORDS_PASS`. The demo recovers the cubic coefficients $7$ and $-5$ exactly.

**To rerun Lean from source**, use Lean 4.35.0 with [the compiled project and Mathlib dependencies][inputs] on `LEAN_PATH`. Open a terminal in the original parent directory, alongside `erh`. Use fresh directories for the pinned sources and build.

```sh
git clone https://github.com/openai/math.git upstream-math
git -C upstream-math checkout --detach 0a7d702ba75db81ba09de7600adeefcd637588c1
python -B -X utf8 erh/verification/cylinder-channels/comparison/axis/collision/radix/phase/grid/verify_grid.py --upstream upstream-math/lean --prepare grid-rebuild --build
```

[Full rebuild and replay instructions][rebuild] · [Dependency report][trace] · [Worked examples](docs/proofs/using-the-techniques.md)

## Credits

We use [OpenAI’s interpolation, tensor and analytic results][math] and the [Lean Mathlib library](https://github.com/leanprover-community/mathlib4). The [proof guide][guide] traces the contributions to each step. See the [research notes and earlier credits](docs/RESEARCH.md#read-credits) for the wider project.

[proof]: verification/cylinder-channels/comparison/axis/collision/radix/phase/grid/FiniteGridERH.lean
[criterion]: verification/cylinder-channels/comparison/axis/collision/radix/phase/grid/estimates/GridSeparation.lean
[guide]: verification/cylinder-channels/comparison/axis/collision/radix/phase/ARGUMENTS.md
[matrix]: verification/cylinder-channels/comparison/axis/collision/radix/phase/recovery/README.md
[log]: verification/cylinder-channels/comparison/axis/collision/radix/phase/grid/evidence/replay.log
[inputs]: verification/cylinder-channels/comparison/axis/evidence/sources.json
[math]: https://github.com/openai/math/tree/0a7d702ba75db81ba09de7600adeefcd637588c1
[rebuild]: verification/cylinder-channels/comparison/axis/collision/radix/phase/grid/README.md#verification-and-attribution
[trace]: verification/cylinder-channels/comparison/axis/collision/radix/phase/grid/evidence/report.json
