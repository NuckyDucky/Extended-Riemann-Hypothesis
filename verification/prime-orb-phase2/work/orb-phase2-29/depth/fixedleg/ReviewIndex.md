# Review and evidence map

The two focused proof groups use the same local Lean 4.37 toolchain. Their full declaration checks read both theorem bodies and types, including imported declarations. The checks verify the local paths and allowed axioms. No independent rebuild of their inputs is claimed.

| Result | Evidence |
| --- | --- |
| Fixed-leg fan, threshold, linear denominator and both price endpoints | [Summary](FixedLeg.md) · Receipts · Lean audit |
| Exact expansion up to 1,002 vertices and a single large failure witness | [Summary](broadcast/Broadcast.md) · Receipts · Lean audit |
| Earlier Depth proof | [Completed catalogue cross-check](DepthCatalogue.md) |
| Precision and the observation stage | [Source and receipt review](PrecisionReview.md) |
| Reflected ranks, square geometry and the signed identity | [Independent written argument](SquareReview.md) |
| Many-site rank limitations | [Written comparison](Ranks.md) |
| Improving placement and threshold beyond the checked fan | [Written derivation and numerical checks](Chains.md) |

The separate catalogue refresh for fixedleg and broadcast had matching receipts and no loaded revision at the last check. An additional catalogue traversal for these two groups remains pending. All work here is private.
