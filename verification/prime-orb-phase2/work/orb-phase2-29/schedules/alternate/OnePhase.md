# A single phase and a fixed high-rank cut

**GREAT NEWS.** [Fixed.lean, lines 44–82](Fixed.lean#L44) closes the exact price type after fixing one compression phase for arbitrarily late scales. The phase is chosen **before** the rate, separator, patch budgets or width. [The second theorem](Fixed.lean#L85) fixes the number of legs, number of vertices and a particular boundary cut, all before the widths. That same cut has rational rank greater than \(2^{664w}\) for arbitrarily large grammar widths \(w\). The input patch width is \(W=2w\), so the bound is \(2^{332W}\). Its full integer table has no allowed exact patch expansion. Both conclusions have Lean receipts.

## What one pass buys

The pointwise host argument still compares the two possible compression requests. The [wider variant](Fixed.lean#L16) uses Slots.pointwise. At every scale there is at least one library without a qualifying compression. If the first task always succeeded with output index 899, enlarging the encoding to 900 would satisfy Wide.First. The spare scale index gives \(B(999)\le B(1000)/4\). If the second task always succeeded at input index 1001, it would handle the recut slabs because \(B(1000)+10\le B(1001)\). These conclusions together contradict Slots.pointwise. A finite choice then gives one hard phase cofinally. We do not learn which phase wins.

[choice](Barrier.lean#L41) checks a separate variant with the actual host slab and a recut witness constructed from a successful first compression. Its proof uses the original smaller first budget. This gives the first row in the table. The main fixed_price proof uses the last two rows.

| Phase | Area index \(m\) | Input \(t\) | Output \(v\) | Rounds \(dT\) | Last width | Final index budget |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| Actual host | \(10^{1300}\) | 100 | 100 | \(8T\) | \(B(197)\) | 200 |
| Wider host | \(10^{1400}\) | 100 | 899 | \(74T\) | \(B(989)\) | 999 |
| Recut | \(10^{1400}\) | 1001 | 10000 | \(758T\) | \(B(10098)\) | 10100 |

With \(R=dT\), the width at level \(r\) is \(4096^r B(t+1)\). We have room for fixed multiplicative and additive losses since \(t+12d+2\le v+100\). The initial volume already includes \(B(1)\), so the exact stock test used in [stuck](Barrier.lean#L147) is \(2^m\le 2a^d\). The [chosen rate](Cold.lean#L137) uses \(a=2^{\lfloor m/d\rfloor+1}\). This divides the exponent in the old choice \(2^{m+1}\) by roughly 74 or 758. It gives no explicit decrease in \(K\) because the separator theorem is existential. The charge budget starts at \(B(v+150)\). [Transition.budget and depth_budget](Transition.lean#L23) cover the full longer schedule. The row count, alphabet, depth and dimension checks remain separate.

## The precise conditional cut

A [level](Barrier.lean#L92) is a well-bounded kit with the entire bundle invariant for the chosen slab family. A broken transition at \(r\) means there is a level at every index through \(r\) and none at \(r+1\), for that same family. We do not require a nested choice of witnesses at all earlier indices. Initialization and trimming at the endpoint alone force such a transition when compression is impossible. This proof uses no grammar advance.

[conditional_price](Barrier.lean#L238) assumes [Repair](Barrier.lean#L217) for each possible run. For every sufficiently large scale it asks that the patch fail at the broken transition. Equivalently, given an expansion at that single width, the next level would be inhabited. The proof avoids a universal compression supplier. Its [full graph](BarrierAudit.json) reaches 2,946 of the 3,849 published slot names and 42 of the 55 extra Epics. It leaves a real mathematical obligation. In particular it avoids Grammar.reset, Grammar.Step.near and HasSeparator.assemblyStep.

[locate](Transition.lean#L63) restores that step. One separator at the inaccessible frontier and a valid catalog for each reset deck would give the next level using the projected bundle invariant. Consequently some ready deck admits no correct catalog. [unavailable](Cold.lean#L28) localizes the obstruction further to one descriptor. All these theorems live in the namespace PrimeOrb.Barrier.

## What the failed patch must contain

The [cold test](Cold.lean#L43) first tries leaving the descriptor in place. The old cooling proof handles terminal records and positive temperatures. For a terminal-free cold descriptor both the new mass and the old mass equal the number \(V\) of vertices. The descriptor can pay for its own unchanged appearance whenever \(4aV\le V+12as\), where \(s\) is its number of legs. The failed alternative therefore satisfies

\[
  V+12as<4aV,\qquad V>3s,\qquad V\le K.
\]

[Instance](Cold.lean#L86) retains preconnectedness, OpenLift in the actual leg order, fixed injective legs, width \(2w\) rules, and at most \(2^w\) local states per vertex. OpenLift allows a compatible extension of each boundary flow. It does not assert the disk identity for every flow. A successful exact disk expansion here would supply a valid catalog entry through the existing fresh alternative constructor. This contradicts the failed descriptor.

## Why a large rational cut is forced

1. [signed_rank](Cuts.lean#L20) is a finite matrix lemma. If an integer matrix has entries bounded in magnitude by \(2^b\) and rational column rank \(r\), then \((b+k+2)r\le 2^k\) guarantees a family of at most \(2^k\) actual rows generating all rows with coefficients in \(\{-1,0,1\}\). Choose actual independent columns. Apply Patch.signed_family to their integer coordinates. Extend each linear relation through their rational span. No rational denominators enter the coefficient bound. This combines the basis argument from the local cylinder rank work with the signed dissociation proof in PatchCut.
2. For this table take \(b=2Kw\) and \(k=665w\). Eventually \(b+k+2\le2^w\). A rank bound of \(2^{664w}\) at each suffix and singleton therefore supplies all needed signed spans. [comb](Cuts.lean#L65) combines leaves and suffixes into a decoder. Its width \(3k+2W=1999w\) fits inside \(1000W=2000w\). [Instance.thick](Cuts.lean#L88) converts the signed digits into legal masked pieces for *all* input tuples, including out-of-alphabet values. The exponents lie between zero and \(2Kw\). The count \(2Kw+1\) fits the expansion budget. Thus some suffix must exceed the rank bound.
3. [by_support and sides](Cuts.lean#L141) use a different upper bound. Each independent nonzero column can be assigned a contributing state on each distinct boundary vertex on that side. Matching assignments give equal columns. Transposition gives the other side. With at most \(2^w\) states per vertex, rank above \(2^{664w}\) forces at least 665 distinct incident vertices on each side. These vertex sets can overlap. Their leg sets are disjoint, giving \(s\ge1330\), hence \(V\ge3991\).
4. The fixed \(K\) bounds the triple of arity, vertex count and suffix index. [constants](Fixed.lean#L85) selects one recurring triple by finite pigeonhole. Tables, vertex labels and maps may still vary. The large rank is a necessary feature of the failed window. It gives no converse and supplies no independent proof of the four-site integer separator.

## Scope and replay

All files were checked individually with the pinned shared Lean 4.37.0 compiler. Each matching log lists propext, Classical.choice and Quot.sound on its printed roots. The input files CofinalInputs.json, Inputs.json, TransInputs.json, ColdInputs.json and RankInputs.json preserve the checked library order for Barrier, Transition, Cold, Cuts and Fixed respectively. The chain starts from the checked PrimeOrbCofinal29. FixedInputs.json gives the ordered libraries for a further file importing Fixed. Historical host, separator, panel, grammar and clipping arguments are still used by the restored proof. These checks concern the tensor machinery, with no claim about ERH.

## Graph results and what was removed

`CheckCuts.log` reports the intersection with the preprint's original 3,849 names separately from the loaded compiler's Tensor owner count. `Compare.json` compares the final price type with the earlier [schedule price](../Grids.lean#L93). Toolchain, printed statement, normalized tree and fingerprint all match. The two complete walks have no missing or unowned names. The final audit and comparison use the working library revision 95ad0cc44b2ca054d54a1bbbf7cd94410171ed377c8b3bb5e59edd46f6299f31. This is evidence from loaded objects and checked source bindings. The repository has not been replayed independently.

| Root | All reached, including root | Local Tensor owners | Original slot names reached | Outside Epics reached |
| --- | ---: | ---: | ---: | ---: |
| [Conditional price](BarrierAudit.json) | 92,556 | 4,257 | 2,946 | 42 |
| [Actual-host variant](ColdAudit.json) | 93,552 | 5,144 | 3,833 | 55 |
| [Final failure](Fixed.lean#L72) | 26,471 | 3,852 | 3,833 | 55 |
| [Final price](FixedAudit.json) | 93,556 | 5,118 | 3,833 | 55 |
| [Recurring rank witness](ConstantsAudit.json) | 28,302 | 3,989 | 3,830 | 55 |

* In the actual-host variant, installing the step restored 887 of the 903 absent published names. That variant brings back 30 Tensor names versus the earlier schedule price. Its advantage is the smaller area index for the actual host. The final variant uses the wider host API and removes that cost.
* [Final price versus Grids](Delta-price.tsv) removes 16 Tensor names and adds four. Compare.json places Fixed on the left and Grids on the right, so its change labels run in the opposite direction. Earlier owner counts were 3,864 for packing and 5,130 at the price root. The [new failure](Delta-failure.tsv) has 3,852 and the new price has 5,118. This is a net reduction of **12** in each matched local comparison. The earlier price had 93,641 names of all kinds, for a net decrease of 85 across all owners.
* The 16 old names include the catalog and its private alternatives argument. The new proof extracts one failed descriptor and rules out an additional no-change case. The other dropped names concern the old quota, area, charge, label, dimension, depth, final width and width slack, together with generated equations or proof auxiliaries. The longer run and the independent charge budget changed these obligations. The four additions are the width equation and Scale.exists_large with two generated proofs.
* The final price reaches Slots.pointwise, the independent single-step proof, and the local obstruction. It avoids Slots.windows, Schedule.windows, Flex.Path.compress, Flex.Path.advance, Grammar.Params.catalog and the separate rank proof. [The rank theorem](ConstantsAudit.json) uses the same fixed-width supplier and has no path to the price root. Each recorded audit has zero missing names and passed the requested presence and absence tests. The engine flags structural back edges, including ordinary structure projections and constructors. The complete walks still reach all 55 extra Epics after reinstalling the step. Independent replacement of the host or of those 55 suppliers remains open.
