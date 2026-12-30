# The Prime Orb, Phase II

## Where do the integer tests come from?

Nick Scott · 29 December 2026 · Working paper

[Read the nine-page PDF](PhaseII.pdf) · [LaTeX source](PhaseII.tex) · [Research archive](../../../verification/prime-orb-phase2/README.md) · [December 28 paper](../2026-12-28/PrimeOrb.pdf)

I started with the price pair and worked backwards. How can I find a single small integer array that annihilates every reading in a list and detects crossed equality? At fixed width this is a finite question. The difficulty is choosing two constants once, so that the height and the length of the list work together at arbitrarily large widths.

The main result of these notes is a choice of equivalent problems. I can exclude a real span of nearby integer arrays, forbid an exact sum of bounded increments, or rule out a family of polygon expansions. Each route gives the required tests at the level of fixed constants. The existing construction of those tests still uses the historical missing-patch argument. An independent construction at the full list length remains open.

## Reading guide

| Pages | Argument | Evidence |
|---|---|---|
| 1–2 | A missing test gives an integer walk whose endpoint is the target. Excluding even its real span suffices. | [Walk](../../../verification/prime-orb-phase2/work/orb-phase2-29/PrimeOrbWalk29.lean) and [equivalence](../../../verification/prime-orb-phase2/work/orb-phase2-29/PrimeOrbNear29.lean) |
| 3 | A polynomial with high relative order and controlled coefficient sum would produce bounded tests. | [Written derivation](../../../verification/prime-orb-phase2/work/orb-phase2-29/IntegerSums.md) |
| 4 | Two intersecting strips give six uniform list and height bounds. After fixing a frame, projected ranks can reduce the count. | [Six estimates](../../../verification/prime-orb-phase2/work/orb-phase2-29/simultaneous/unequal/Review.md) and [projected ranks](../../../verification/prime-orb-phase2/work/orb-librarian-postmask29/PostMask.md) |
| 5–6 | A single recurring failure suffices. The polygon formulation admits a converse with all reciprocal scales at once. | [One phase](../../../verification/prime-orb-phase2/work/orb-phase2-29/schedules/alternate/OnePhase.md) and [square equivalences](../../../verification/prime-orb-phase2/work/orb-phase2-29/PrimeOrbEquivalent29.lean) |
| 7 | Ordered quaternion area enters a price proof. A legal cycle makes every pivot expensive to isolate. | [Area and substitution](../../../verification/prime-orb-phase2/work/orb-phase2-29/area/Quaternion.md) and [cycle](../../../verification/prime-orb-phase2/work/orb-det-main29/README.md) |
| 8 | Cyclic recovery, signed prime weights, the cost of equality and recovery with faulty visits. | [Cylinder proofs](../../../verification/orb-cylinder/proofs) and [extended verification](../../../verification/prime-orb-phase2/work/orb-phase2-29/host/results/52451259566/checked.json) |
| 9 | Which arguments supply the tests, and which only use them? | [First entries](../../../verification/prime-orb-phase2/work/orb-librarian-web-audit29/FirstExits29.tsv) and [departures](../../../verification/prime-orb-phase2/work/orb-librarian-web-audit29/OldOnly16.tsv) |

## Reproducibility

The PDF links to [the mathematical snapshot](https://github.com/NuckyDucky/Extended-Riemann-Hypothesis/tree/33109f93cfcc88a13c5d8e797a1ceb4c0ddc4609/verification/prime-orb-phase2) and the preceding publication. The [current evidence guide](../../../verification/prime-orb-phase2/README.md) adds both complete GitHub Actions reports. The extended run includes the earlier run's sources. It passed 344 modules and 7,526 replayed declarations with 409 requested axiom reports. The joined price graph comes from a separate local Lean environment. Each notebook and draft should be read with the [source ledger](../../../verification/prime-orb-phase2/Sources.tsv).

For an offline check from the repository root run `python -I -B verification/prime-orb-phase2/Check.py`. This reads the saved evidence. Instructions for the Lean build are in the [workflow](../../../.github/workflows/orb-cylinder-437.yml).

The [vector figure](PricePaths.pdf) is included. To regenerate it, run `python -I -B PricePaths.py` in this directory with ReportLab available. [The script](PricePaths.py) reads the two recorded graph summaries. To typeset, run `pdflatex -no-shell-escape -halt-on-error PhaseII.tex` twice in this directory. The second pass supplies the bookmarks.

## Questions for the next manuscript

1. Can one construct the polynomial on page 3 with relative order bounded below independently of the width? A usable construction would have to control both its degree and its absolute coefficient sum.
2. Can the exact sum and zero total coefficient restrictions on the increments rule out the target in cases where a linear rank test is inconclusive?
3. Can a replacement at one of the 544 initial suppliers be carried all the way to the price pair? Check the exact theorem type, all affected declarations and the full dependency graph after each substitution.
