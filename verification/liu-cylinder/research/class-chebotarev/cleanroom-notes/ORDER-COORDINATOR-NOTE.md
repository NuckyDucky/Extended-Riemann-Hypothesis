# Coordinator note for `cleanroom-order-20261224` (not for the implementer)

## What the spec writer had seen beforehand
From `PRICE-CHAIN-MAP.md` and the chain walks:
- **[OpenAI]** `AsymptoticOrder.of_prices` is proved through `Menu.compare_of_unit`, which uses `Tropical.Compatible.iterates`, together with `Menu.compatible`, `coin_unit`, `coin_ne`, `Price.of_tropical` and `AsymptoticOrder.of_iterates`.
- The order calculus lives in `Composition.lean`: `Dominated.tx`, `of_sub`, `trans`, `mul_right`, `union`, `of_iterates`.
- The writer has not read those proofs line by line.

## How SPEC.md was produced
- The definitions and statements were extracted mechanically (`lean/InterfaceExtract.lean`, `lean/PrintInterface.lean`).
  - The extractor walks definition bodies, constructor types and field types, never proofs.
  - It found 54 definitions and types, plus 34 proofs embedded in definitions.
- Statements come from Lean `#check` of the 23 targets: the `nonTree` frontier theorems, with `_simp_N` forms mapped to their base theorems and `_proof_N` dropped.

## Withheld and possible steers
- **Withheld from SPEC.md.** The `Menu` construction and every proof route named above.
- **Possible steers.**
  - SPEC points to the clean-room tropical file (Theorems C, E, I, A) as the tool for max-plus duality. `of_prices` (prices ⇒ order) is a spectral-theorem statement, so a Strassen–Fritz duality is the natural route regardless. The tropical file is our own clean-room work.
  - The literature list is the standard one for asymptotic spectra.
- **Interface import.** The implementer imports `Schanuel.TensorPrice.Mask`, which also brings OpenAI's theorems into scope. Independence is enforced by rules (no OAI theorem references, `simp only`, no library search) and by a dependency audit afterwards. In the audit, only definitions, structures, constructors, projections, equation lemmas and the 34 embedded proofs are allowed.

## Implementer's provenance report (status 3, 24 December about 09:45)

- **Outside context seen.** Copies of Nick's recent chat messages (at spawn and later) and the auto-memory index lines. They carried no proof content for these targets, and the implementer used none of them.
- **Folders listed.** It listed folder names in `L37` once, to find the checker. It also listed the `cleanroom-tropical` folder and opened only `CleanTropical.lean` and its NOTES.md, as allowed.
- **Progress.** 22 of 23 targets proved. The coordinator independently audited a snapshot: 54 OpenAI references, all definitions, fields or embedded proofs, and no OpenAI theorem.
