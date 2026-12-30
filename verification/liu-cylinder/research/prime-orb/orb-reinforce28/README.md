# Prime Orb | The removal experiment

We first checked the full proof with its existing suppliers. We then withheld those suppliers in a separate working directory and kept the clients, including statements that could no longer be formed. Each repair must pass both a comparison of signatures and a fresh Lean replay of the same client terms. The Lean namespace stays stable so a changed proof can occupy the same place in a client application.

## What the current results establish

The [carry comparison](Pulse.md) gives the strongest tested saving from this construction. It counts the complete allowed alphabets on both sides using a digit injection. [The supply of scales](PulseScales.lean) and [one sample at all wider allowances](PulseSample.lean) make the quantifiers explicit. See the [complete cutoff for the scale parameters](Scales.md) and [the nested receiver](Readouts.md) for the stronger quantifiers. A separate [review of heights](Height.md) spells out which stronger estimates need additional arguments.

* The [supported proof](ReplaySupported.log) has three routes to the project's ERH statement. The [paired route](../orb-arithmetic27/BridgeOrbit.lean) keeps the two physical displays and their partial last blocks. The [first route](../orb-arithmetic27/BridgeFirst.lean) uses a fixed positive test from the ordinary display. The [digit route](../orb-arithmetic27/BridgeDigits.lean) reads the full tuple of high digits. Its scale guarantee is eventual for each fixed length. The starting scale may depend on that length.
* The decisive comparison on the latter two paths uses a fixed positive gain and an upper bound tending to zero. The original channel theorem supplies an existential loss. For a given loss \(L\) and \(q>1\), the first integer \(k\ge0\) making \(k\log(q)/100-L>0\) is zero for \(L<0\) and \(\lfloor100L/\log(q)\rfloor+1\) otherwise. This is the exact threshold for this lower bound. A claim of optimality among all receivers would require another argument.
* The [full starting replay](supported/sealed.json) covers 544 original local modules and 2,411 additional project modules. Of 78,807 distinct declarations, 78,657 were kernel eligible, including 29 already present in the upstream environment. The replay left 150 unsafe or partial declarations outside its proof count. It also checked a sharp Chebotarev endpoint and the original orbit price certificate. These remain supported results.
* The [source copy](removed/source) preserves all 500 local modules outside the 44 direct ports. The [replay of the surviving proof terms](Retained.log) checked 3,082 declarations from 311 modules with no project imports. The stricter provenance filter leaves 2,896. This establishes an import boundary for those terms. It cannot assign intellectual authorship.

* The [combined replay](clients-Pulse/sealed.json) adds the 26 new modules through the nested sample and the scale classification to the fifth replacement. Its [independent audit](ExternalReview.md) confirms the joint reach of 173,026 names. The [new moving-band results](Scales.md#one-receiver-at-fixed-j) have separate checks.

## What breaks

The same 6,247 local declarations are eligible for each of the first four comparisons. A lost definition or lemma in a statement takes priority over a failure of its proof. A term-only failure has an intact type.

| Withheld suppliers | Intact | Statement affected | Proof only |
|---|---:|---:|---:|
| Tensor modules | 4,262 | 1,881 | 104 |
| Theorems in the OpenAI modules and 44 direct ports | 3,567 | 2,219 | 461 |
| All declarations from those modules | 3,089 | 3,101 | 57 |
| All other project modules, including the ports | 3,082 | 3,114 | 51 |

The first three rows are [dependency calculations](removed/counts.json). The last row also has a fresh kernel witness. The comparison explains why keeping every application matters. A replacement theory must provide the objects and normalizations used in statements as well as the inequalities used in proofs. The six named examples in the [survival log](Retained.log) include the two-display formula, its identification theorem, the price on an alphabet and the exact slot threshold.

## Results that survive outside the pricing library

[OrbCharge](OrbCharge.lean) proves that the least budget in labels, given a key, is governed by the largest number of different answers inside any single key class. The recoding preserves equality of the whole combined observation in both directions. Six distinct records with two known keys and three answers per key need exactly three supplemental symbols. An empty source is covered.

[OrbCharge](OrbCharge.lean) also gives the high-digit price and the strict integer threshold using Mathlib. The sufficient slot saving on the two actual halves is now at least \(700+\lfloor16\,000\,479\,999/\log q\rfloor\) for \(q\ge10^6\). [The calculation](Budget.md) separates the limiting loss from the finite-scale remainder and supplies the matched comparison that the first arithmetic lemma assumed. The [sharper width schedule](EnvelopeReceiver.lean) saves another \(\lfloor200(e^q-e^{0.840897q})\rfloor\) slots against the explicit old width allowance. Both tests can run at the same sufficiently large scales. The resulting [prime-excess proof](BudgetReceiver.lean) retains project dependencies.

[OrbSplit](OrbSplit.lean) gives a Mathlib proof for the final split of a 27-bit block into 27 signs. It separates the strict gain for powers in (0,1) from the finite row search in [FiniteRoute](FiniteRoute.md). The latter is a separate enumeration of specific rows.

## Cumulative replacements

Each step retains every original downstream application and all previous repairs. An intact name alone would be weak evidence. The isolated checks compare signatures and proof terms. The full checks redirect the original consumer imports before kernel replay.

| Original provider | Replacement | What remains useful | Check |
|---|---|---|---|
| Label.CenteredPrice | [OrbCentered](OrbCentered.lean) | Recover center costs, increments and the price of an extra answer given a key | [Interface](CheckInterface.log) · [Replay](ReplayExchange.log) · [Seal](refitted/sealed.json) |
| Price.View.Sum | [OrbViewSum](OrbViewSum.lean) | Charge tagged slices and combine weights of equal observations | [Interface](CheckViewSum.log) · [Replay](ReplayViewSum.log) · [Seal](step-ViewSum/sealed.json) |
| Price.Sum | [OrbLayoutSum](OrbLayoutSum.lean) | Use the view argument on layouts and omit zero terms after grouping | [Interface](CheckLayoutSum.log) · [Replay](ReplayLayoutSum.log) · [Seal](step-LayoutSum/sealed.json) |
| Price.Sampling | [OrbSampling](OrbSampling.lean) | Reuse one sample for repeated places whose weights sum to one per place | [Interface](CheckSampling.log) · [Replay](ReplaySampling.log) · [Seal](step-Sampling/sealed.json) |
| Tensor.Diagonal.SeparatorNumeric | [OrbNumeric](OrbNumeric.lean) with [OrbFuel](OrbFuel.lean) | Exact maximum over the allowed indices for this multiplier, plus separate smaller bills for short inputs | [Interface](CheckNumeric.log) · [Replay](ReplayNumeric.log) · [Seal](step-Numeric/sealed.json) |
| Price.Scale | [OrbPriceScale](OrbPriceScale.lean) with [OrbMean](OrbMean.lean) | Gaussian width under affine similarities, Minkowski addition and the zero scale of soft prices | [Interface](CheckScale.log) · [Replay](ReplayScale.log) · [Seal](step-Scale/sealed.json) |

## Replay and evidence

See the [procedure](Methods.md), [supplier notes](FirstSuppliers.md), [longer arguments](LongerRoute.md) and [finite checks](FiniteRoute.md). The [stale dependency case](diagnostic/README.md) records a real failure that an unchanged graph alone did not detect. The current runs use the shared compiler and a private output path. A replay program reads the project objects as input and admits only upstream modules as its initial environment. The scope in a PowerShell receipt records how that program was launched. It does not specify what the inner kernel imported.

The reference sources for the borrowed interfaces are in the pinned OpenAI math checkout at `0a7d702ba75db81ba09de7600adeefcd637588c1`, Apache-2.0. These tests concern specific proofs and module dependencies. The full argument still uses that library.
