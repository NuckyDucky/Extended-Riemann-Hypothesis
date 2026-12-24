# Coordinator note for `cleanroom-shifted-20261224` (not for the implementer)

This note records what the spec writer saw before writing `SPEC.md`, for the later leakage review.

- **Definitions.** Copied verbatim from **[OpenAI]** `Tensor/Layout.lean` (`tmul`, `wire`), `Tensor/Price.lean` (`bits`) and `Tensor/WireGeometry/Crossing.lean` (`W`, `Quad`, `rev`, `Cut`, `Cut.eval`, `Works`, `CutSizes`).
- **Statement.** The statement of `WireGeometry.shifted` (`Crossing.lean:41`).
- **What the writer knew of the method.** The proof's call structure: `exists_scaled_dimensions`, `laurentCrossingIdentity`, `truncatedIdentity_of_laurent`, `coefficientIdentity_of_truncated`, `exists_integral_factors` and `pairing_left_inverse`. The docstrings of the fermion books: Wick expansion, CAR, the Wick kernel's two tails, and fermionic energy states with log-counts growing like √energy. In short, the mechanism: wire energy cutoffs, and bridges counting states at the summed energy.
- **Withheld from SPEC.md.** All of the above method. The "Remarks" (the trivial range |δ| ≥ 2tu, and the squares of the rates summing to 2(t²+u²)) follow from the statement alone.
- **Literature policy.** Work before 1 November 2026 only, and no paper citing OpenAI's tensor geometry or answering Naslund's crossing problem. This keeps the fermion construction from leaking in secondhand (for example via Bulgaru, Hexagon 2612.00814).
