# Completed AxiomMath interface mismatch

The [interface job](https://github.com/NuckyDucky/Extended-Riemann-Hypothesis/actions/runs/47644316753/job/146065724049) completed both exact kernel comparisons against `AxiomDedekindStableChallenge.statement`. Both returned `.ok false`: `comparisonCompleted: true`, `status: mismatch`, and `matches: false`. Neither comparison timed out or reported a kernel error. Main took 21.054 seconds; quantitative took 20.948 seconds. Both candidate roots reported exactly `propext`, `Classical.choice`, and `Quot.sound`. The receipt remains `accepted: false` and `providerIssued: false`.

The two roots are `AxiomMainArchived.DedekindZetaZeroFree.dedekindZeta_ne_zero` and `AxiomMainArchived.DedekindZetaZeroFree.Quantitative.dedekindZeta_ne_zero`. Their recorded transported type expressions are identical. The fresh processes requested complete private imports and each loaded 5,211 modules. The separate independent candidate replay was still running when this evidence was retained; this interface result makes no claim about its outcome.

## What the retained types show

The transported statement uses `AxiomMainArchived.DifferentiableOn`, while the required native statement uses `DifferentiableOn`. Their recorded definition bodies agree except for the reference to archived versus native `DifferentiableWithinAt`. That next pair likewise agrees except for archived versus native `HasFDerivWithinAt`. These observations identify a concrete definition chain to inspect; they do not establish that this is the only cause of the failed comparison or prove those predicates equivalent.

The raw statements also obtain the complex topology through different instance expressions: the candidate uses `CommCStarAlgebra.toNormedCommRing` and `instCommCStarAlgebraComplex`; the native statement uses `NormedField.toNormedCommRing` and `Complex.instNormedField`. The present output does not isolate whether those topology expressions agree definitionally, propositionally, or contribute to the mismatch.

## Precise next obligation

A useful next bounded experiment is to inspect and compare the archived/native `HasFDerivWithinAt` definitions and their transitive prerequisites, and separately compare the two exact complex topology expressions. Any proposed interface adapter must prove, in Lean and with the same permitted axiom boundary, that the actual transported statement yields the unchanged native statement. A wrapper that merely renames constants or replaces the target is insufficient. The original proof/source identity checks, independent candidate replay, exact native provider statement, and downstream provider/entry gates must remain in force.

No small repair is established by these diagnostics. The next action is a focused definition/interface obligation, not another unchanged full transport run. A failed definitional equality check does not by itself prove mathematical inequivalence, circularity, or a counterexample to the original theorem.

The exact comparison, axiom, raw type, resource, and source evidence is retained beside this note and authenticated by [provenance.json](provenance.json).
