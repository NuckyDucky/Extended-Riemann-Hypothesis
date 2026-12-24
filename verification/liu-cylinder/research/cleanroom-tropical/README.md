# Clean-room tropical duality (24 December 2026)

`CleanTropical.lean` (namespace `CleanRoom.Tropical`, Mathlib only) proves four results:
- the tropical comparison theorem (C);
- constrained price extension (E);
- extension along a join-preserving monoid map (I);
- the amortization lemma (A).

**Provenance.** The statements are an interface taken from **[OpenAI]** `Tensor/Tropical/Separation.lean` (`Compatible.iterates`, `Compatible.extend`, `Compatible.extend_image`, `le_of_amortized`). A fresh agent received them in `SPEC.md`, as statements and literature only. Its session record shows that it read only that specification, Mathlib sources and arXiv. It never opened OpenAI's file or the earlier adapted re-proof (`class-chebotarev/lean/TropicalDuality.lean`).

**Method.** The proof follows T. Fritz, *Abstract Vergleichsstellensätze for preordered semifields and semirings I* (arXiv:2003.13835):
- an idempotent form of the polynomial identity (Lemma 5.1);
- one-step extensions with a multiplier in place of division (Lemmas 6.3–6.4);
- Zorn's lemma and totality (Prop. 6.5, Thm. 6.6), generalized to an asymptotically stable set of forbidden pairs;
- an explicit rate functional in place of Hölder's embedding (cf. Thm. 4.2).

**What it avoids.** The proof uses none of OpenAI's distinctive choices: catalytic or cancellative closure, the `impose` encoding, binomial cancellation, or the amortization exponents. Its features shared with OpenAI's proof are either forced by the shared statements or standard in the literature. One example of a forced feature is combining two violated constraints as (s₁s₂, t₁s₂ ⊔ s₁t₂).

**Bridge.** `class-chebotarev/lean/CleanRoomBridge.lean` derives OpenAI's four statements, each stated as `type_of%` of the OpenAI declaration, from these theorems alone. A dependency audit confirms the bridge reaches OpenAI's definitions and structure fields but no OpenAI proof. All results depend only on `propext`, `Classical.choice` and `Quot.sound`.

**Review.** `review/COMPARISON.md` gives the verdict: clean-room, with the interface fixed by OpenAI's statements. It has 18 findings with file:line evidence.

**Corrections to `SPEC.md`.** The spec is kept exactly as the agent received it.
- It credits "A generalization of Strassen's theorem on preordered semirings" (Order 2022) to Fritz. It is by **Péter Vrana** (arXiv:2003.14176), and was not used.
- Lemma A revealed that an amortization lemma suffices. This is a mild steer. The downstream chain needs it as interface.

**Checks.**
- `check_bridge_copy.py` confirms the bridge's embedded copy matches `CleanTropical.lean`. The local checker builds no `.olean` files, so the bridge must carry a copy.
- CI group: `verification/lean437/scopes/cleanroom-tropical.json`.
