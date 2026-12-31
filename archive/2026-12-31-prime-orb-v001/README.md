# Prime Orb research, 31 December 2026

I recover an erased upper root from two surviving roots and determine the first cancellation of the full ordered quaternion sum. The [manuscript continuation](Continuation.md) gives the argument, the finite comparison and the hypotheses connecting the calculations. It follows the [continuous paper](../../docs/preprints/2026-12-30-integrated/README.md) and the [30 December Lean checkpoint](../2026-12-30-prime-orb-lean-v001/README.md). I incorporated these results in the [292-page paper](../../docs/preprints/2026-12-31-integrated/ThePrimeOrb.pdf). The [growing cylinder](../../docs/GrowingCylinder.md) leads to the proof and both numerical controls.

## Resume here

1. Read [the two ellipses and the growing cylinder](ellipse-research31/README.md), [the exact recovery argument](ellipse-research31/review-session/growing/Recovery.md) and [the blind experiment](ellipse-research31/review-session/growing/reverse-test/Report.md). One increasing sequence of circles works for all fixed upper roots. Two different single-survivor bands determine a nonconstant affine filter. Both the radius and the phase enter the test for an erased site.
2. Read [the cancellation proof](orb-lean31/Mixed31/Mixed.md). The first full cancellation has zero-based support 0, 15, 23432169134926, 382168939937892 and 382168939937893. [Full.py](orb-lean31/Mixed31/Full.py) verifies the supporting plane, adjacent nodes and five masses. The four-coordinate result has a written proof and interval certificates. Its remaining Lean work starts with the common left multiplier and the support inequality. [Quartets31](orb-lean31/Mixed31/Quartets31.lean) contains the existing order, two-coordinate support and finite-height harmonic results.
3. Review [integer-grid measurements](hex-final31/Report.md), [quaternion measurements](hex-quat31/Report.md), [six-slot recovery](hex-quat31/incidence/links/README.md) and the [five later checks](slotlinks31/Proofs.json). The [independent review](digest31-review/Review.md) examines the periodic cancellation and squarefree ideal sum.
4. At 23, use [the root-count extension](orb-lean31/Turn31/OrbFourth31.lean), [inertia](orb-lean31/Compare31/LocalAction31.lean), [the Gaussian comparison](orb-lean31/Compare31/LocalQuartic31.lean) and [the two rotation formulas](orb-lean31/Compare31/Quarter31.lean). The extended turn sum adds $22\log(23)/529$ on sets containing 23. The original regular cores exclude it.
5. For the arithmetic argument see [the Abel and interval work](orb-lean31/Landau31), [signed transfer](hex-quat31/incidence/Transfer.md), [the Chebyshev estimate](orb-lean31/Mixed31/Cheb31.lean), [the 31-prime experiment](orb-lean31/Mixed31/PrimeExample.py) and [the outstanding estimates](ellipse-research31/DOTS.md). The signed long-factor estimate and an independent arithmetic upper bound remain open. Retain the historical separation proof in its unrestricted range.

## Verification

Run `python -B Check.py` here with Python 3.10 or later. The standard-library checker matches each saved source to its receipt, verifies archived digests and checks the selected audit records and trial inputs. All 151 current Lean source paths have receipts. The 147 distinct current source hashes include 76 distinct ellipse sources. Six historical source versions are stored separately. Earlier unsuccessful logs remain available as research history.

The [ellipse statement index](ellipse-research31/index/README.md) counts 923 theorem declarations and five lemmas in its own 76 modules. Its [closing record](ellipse-research31/matrix/Status31.json) lists 41 complete selected audits, six deferred audits and 32 awarded points. [Missing-root recovery](ellipse-research31/matrix/missing-signal-audit.json) reaches 59,470 declarations with zero missing entries. These counts describe that project. New compilation and transitive audits require the original ordered imports and the shared Lean 4.37.0 toolchain.

With python-flint 0.9.0 and assertions enabled, run these independent numerical checks from this directory.

```sh
python -B orb-lean31/Mixed31/Threshold.py
python -B orb-lean31/Mixed31/FirstFailure.py
python -B orb-lean31/Mixed31/Full.py
python -B orb-lean31/Mixed31/PrimeExample.py
python -B orb-lean31/Mixed31/TwoReadings.py
python -B hex-quat31/incidence/links/Single31.py
```

For the [blind experiment](ellipse-research31/review-session/growing/reverse-test/Report.md), run the two Cases.py passes and Score.py in a disposable copy because those scripts regenerate JSON. Existing local paths in evidence describe the original machine. The six research folders are siblings under the original work directory. Reuse the pinned local library for builds. Preserve the original logs.

[Evidence.json](Evidence.json) links Lean sources to content-addressed receipts. [ReferenceHashes.json](ReferenceHashes.json) identifies third-party input copies by hash. See [the upstream source pin](ellipse-research31/openai/LeanPaths.md) for the original project. The snapshot excludes third-party papers and extracts, vendored reference copies, local leases, queue records, backup logs, caches and compiler binaries.

## Source revision

Nick Scott · [37339006c5](https://github.com/NuckyDucky/Extended-Riemann-Hypothesis/tree/37339006c5313a5409f67c9778902947df572698/archive/2026-12-31-prime-orb). The versioned deposit preserves all proof files, data, scripts and receipts byte for byte. I updated this page and its checksum for the repository links and added the snapshot manifest.
