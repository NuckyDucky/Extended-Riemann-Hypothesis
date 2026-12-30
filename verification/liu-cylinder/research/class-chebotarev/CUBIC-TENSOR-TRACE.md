# Where GreenGridCubic needs the tensor geometry

Read-only trace at commit `2b0a04f2` of
`L37/revision-work` (NuckyDucky/Extended-Riemann-Hypothesis). Nothing was
built or changed. Written 2026-12-23.

## The chain

```
GreenGridCubic.cubic_rate : Decay F 3 (3920/3923)
  = cubic_of_pair (matrix_pair F 100000)                  -- GreenGridDecay
      decay_of_pair uses `guards` ONLY via
      GreenGrid.clear hJ guards : f z ≠ 0 for Re z > cutoff J   -- GreenGridScale
          cutoff J = 1/2 + 51/(2J+100)
          clear uses guards.1 (ℚ, identity) and guards.2 (K, g ≠ 1) in `vanish`
  matrix_pair = pair_of_control (control_of_matrix matrix_obstruction)  -- GreenGridMatrix
      control_of_matrix : RecoveryPrice.Obstruction → AxisSparse.Control  -- RecoveryERH
      matrix_obstruction  -- OpenAI diagonal argument (OPENAI MARK, tensor geometry)
```

`GreenGridMatrix.lean` says it itself: "The historical tensor input is used
only here."

## What the tensor supplies, exactly

```lean
def Guard K J use := ∀ P : ScaleParams, P.J = J → ∃ q, 1 < q ∧
    Along q P (fun s => ∀ g, use g → ¬ s.Excess g)
def Pair K J := Guard ℚ J (· = 1) ∧ Guard K J (· ≠ 1)
-- Along = at infinitely many powers q^k, EVERY scale reading has no band excess
```

The contradiction inside `vanish` has two halves, with opposite quantifiers:

| Half | Statement | Source |
|---|---|---|
| Force | a zero with Re z > cutoff J gives excess at every late power (`DenseAt`) | `AxisMean.select`: the cylinder's own reading |
| Cap | no excess at infinitely many powers (`Along`) | `Control`, i.e. the tensor obstruction |

`AxisSparse.meet` puts them together and gets a contradiction. The force half
is already ours. **The cap is the only thing the tensor geometry supplies to
this file.**

## Why the cubic bound is downstream of a quasi-ERH strip

`decay_of_pair` uses `Pair` for one thing only: the zero-free half-plane
Re s > 1/2 + 51/200100 ≈ 0.500255. The Decay rate 1 − 3ε, with
ε = 1/3923 just above 51/200100, then follows from `score_bound` and
polynomial growth.

So, as a statement, **GreenGridCubic is a consequence of a quasi-ERH strip
for ζ_K**, and the tensor is how that strip is currently bought. A
cylinder-native replacement therefore has to prove a zero-free strip of
width below 1/3 · (1/2), here about 0.000255. That is open, and it is
essentially the main problem.

Two consequences:

- The cubic and all-powers tails can't be a route *to* the strip. They are
  readings *of* it.
- Any cap proved independently would replace `matrix_pair` with no other
  change. `cubic_of_pair` and `decay_of_pair` contain no tensor content.

## Link to our margin ladder

`cutoff J = 1/2 + 51/(2J+100)` is exactly the half-plane in
`margin-ladder-20261223` `margin_clear` (MarginGuard → ζ_K ≠ 0). So
`MarginGuard K 100000 (·≠1)` plus the ℚ case could stand in for `Pair K 100000` in
`decay_of_pair`. That would be a tensor-free plug, through Theorem R and per-class
Chebotarev, *if* the ClassBound inputs are proved without the strip. Theorem R
needs a starting zero-free region β′ < reverseCut J, so the ladder only
moves the problem up a rung. It does not remove it.

## The replacement target, in cylinder terms

> For every Galois K (and for ℚ), there is a base q > 1 such that for every
> scale with J = 100000, the band excess vanishes in every direction
> (g = 1 over ℚ; g ≠ 1 over K) at infinitely many late powers q^k.

That is the "arbitrary late windows" statement. The painting route
(XiBlocks `Blocks`) aims at the same kind of cap in harmonic-mass form. Both
are sufficient for ERH. How they compare is checked in Lean in the next section.

## Cap versus Blocks, checked in Lean (2026-12-23)

Files: `lean/CapBlocksXi.lean` (Xi lib `tmp/xi24836955/lib` +
`RESULTS/cylinder-thesis-437/check` + the hankel list) and
`lean/CapStripGrid.lean` (LadderLink.paths.txt). Both pass on 4.37.0, and
every axiom report is [propext, Classical.choice, Quot.sound]. No `sorry`.

| Theorem | Statement |
|---|---|
| `CapBlocks.blocks_rh` | Tracks K D → Blocks K D → DedekindZetaRH K |
| `CapBlocks.rh_blocks` | (RH K → RootBound) → RH K → Blocks K D |
| `CapBlocks.blocks_iff_rh` | given von Koch: Blocks K D ↔ DedekindZetaRH K |
| `CapBlocks.blocks_transfer` | Blocks does not depend on the tracking norm |
| `CapStrip.strip_of_pair` | Pair K J → f ≠ 0 on Re z > cutoff J |
| `CapStrip.cutoff_small` | cutoff J → 1/2 |
| `CapStrip.halfplane_of_pairs` | Pair K J for every J ≥ 100000 → f ≠ 0 on Re z > 1/2 |

`critical_of_root` comes from the unchecked `XiConverse.lean`. This is its
first passing check.

**Answer.** Neither implies the other directly. They sit at different
strengths:

- **Blocks (one field)** is ERH-strength. Lean proves it is *equivalent* to
  DedekindZetaRH K, with the only extra input being the classical von Koch
  bound (RH → deficit ≤ X^(1/2+ε)). That bound is not in Mathlib.
- **The cap at one J** (what GreenGridCubic uses) is strip-strength:
  Re z > 1/2 + 51/(2J+100) only.
- **Caps at every late J** reach the open half-plane Re z > 1/2 for the
  OpenAI `IsContinuation` function.

So Blocks ⇒ cap is open: it would need RH K ⇒ "no band excess at
infinitely many powers", and no such converse exists in the libraries. A
single-J cap ⇒ Blocks would mean a strip implies RH, so it can't be
expected. A family of caps over all J ⇒ Blocks would close once two links
are in place:

1. IsContinuation half-plane ⇒ `DedekindZetaRH K` (the `IsDedekindZeta`
   interface, plus the functional-equation reflection to Re < 1/2). This is
   not bridged anywhere in these libraries.
2. von Koch, for the step RH K ⇒ Blocks (`rh_blocks`).

The two routes ask for the same thing, at least at the level of RH(K). The
cap asks for it one late window at a time; Blocks asks for it as one
harmonic mass. Neither is a weaker sufficient hypothesis than the other.

## The bridge: caps ⇒ RH(K) ⇒ Blocks (2026-12-23)

The bridge already existed:
`FieldTarget.PrimePairs.RelativeERH.from_right` (2b0a04f2,
`comparison/source/RelativeERH.lean`, compiled in `unified20/lib`) turns
"every `IsContinuation` f is nonzero on 1/2 < Re z < 1" into
`DedekindZetaRH K`. The reflection to Re < 1/2 comes from the
`existsContinuation` package (OPENAI MARK, 0a7d702b). No tensor geometry
is involved.

Added to `lean/CapStripGrid.lean`. It passes on 4.37, and all axiom reports are standard:

| Theorem | Statement |
|---|---|
| `CapStrip.rh_of_halfplane` | IsContinuation half-plane Re > 1/2 ⇒ DedekindZetaRH K |
| `CapStrip.rh_of_pairs` | Pair K J for every J ≥ 100000 ⇒ DedekindZetaRH K |

Together with `CapBlocks.rh_blocks` (CapBlocksXi.lean), the chain reads

> caps at every late J ⇒ DedekindZetaRH K ⇒ (with von Koch) Blocks K D.

**Caveat on joining.** `lean/CapToBlocks.lean` states the composite
`blocks_of_pairs` in one file. It does not load. The GreenGrid tree and
the Xi tree each define `FieldTarget.rationalPrimeSplitsCompletely` (from
`DedekindGaloisSplitCells` and `CylinderRankData` respectively), so Lean
refuses the joint environment (see `CapToBlocks.log`). Fixing that
needs a rebuild of the shared trees, which is out of bounds here. The two
halves are separately kernel-checked and meet at the same
`ArtinPrimitiveRootsConjecture.DedekindZetaRH` definition (the DeepMind
formal-conjectures text in `lean-ideal73/FieldTarget.lean`). They have not
been checked in one environment.
