# The prime cylinder's price chain in spectral-diversity terms, and what can be replaced

*24 December 2026. Read from `RootedPrice.lean` and the OpenAI sources it imports (upstream revision 0a7d702b; the copy read here is the local 4.35 stage). Dictionary from Bryant and Tupper, arXiv:2612.34058. OpenAI material is marked **[OpenAI]**.*

## First, credit: what the cylinder already proves independently

`verification/cylinder-channels/.../rooted/RootedPrice.lean` and `verification/cylinder-crossing/` already contain much of what I re-derived. My OBSTRUCTION-AUDIT §4 missed this:

- **`Obstruction` restated:** `BalancedCounts ↔ Collisions ↔ Counts ↔ Centering ↔ Separation ↔ Remaining ↔ RootedPrice.Obstruction`, all exact Lean equivalences.
- **Cut and flattening bound** in the real modulo-ℤ regime: `CylinderCut.one_cut` and `CylinderRectangle`. **Linear lower bound** `CylinderScale.linear`: 2w + 1 < 6r. My F₂ flattening argument is the exact-field shadow of this.
- **Exponential lower bounds for restricted classes:**
  - low-rank opposite faces: `CylinderProducts.exponential`, `CylinderContrast`;
  - block-factorized lists: `experiments/mixed-cuts`;
  - nonnegative sums, with a sharp count: `experiments/support-leakage`.
- **Unrestricted dense lists remain open** (`CylinderCore.Dense`).

## The chain, step by step

| Step | Statement | Inputs | In diversity terms | Replaceable classically? |
|---|---|---|---|---|
| `direct`, `cannot_buy` | Obstruction ⇒ ¬AsymptoticSpan(cross 1, stock) | Nick's `AxisResidue.dyadic`. **[OpenAI]** definition of `AsymptoticSpan`: x^n is spanned if every short integral dual vector (entries integral, every embedding ≤ 2^{cn}) that kills ≤ 2^{εn} packet words also kills x^n | The crossing is outside the **arithmetic** asymptotic span | Already Nick's proof. The definition is the same notion as Nick's `CylinderRelation.Tests` (short integer tests), so it can be restated in Nick's own terms. |
| `nonTree` | ⇒ ∃ p : Price ℚ S with NonTree p.d | **[OpenAI]** `AsymptoticOrder.of_prices` = `Menu.compare_of_unit` = **`Tropical.Compatible.iterates`**, plus `Menu.compatible`, `coin_unit`, `Price.of_tropical` | **A four-point arithmetic spectral diversity with a strict four-point gap.** That is exactly Liu's **E**, so `nonTree` proves Obstruction ⇒ E. | **Yes for the duality core** (below). The compatibility and power-unit facts about the arithmetic order are elementary closure properties of short tests and can be re-proved for Nick's own order. |
| `plane` | non-tree price ⇒ ∃ q : Price K Plane with q.d = dist (every char-0 K) | **[OpenAI]** `Cube.Geodesic.plane`, `extend_field`, `wirelaws`, `stretch`, `compact` | Upgrade a strict-gap spectral diversity to the **mean-width (Euclidean)** spectral diversity. This is OpenAI's Euclidean-geometry theorem (Bryant–Tupper §6). | **No classical replacement is known.** Bryant–Tupper §7 lists characterizing spectral diversities as open. |
| `laws` | the bundle `TensorPrice.Laws` | mixed | — | `compare` = the duality (replaceable). `summation`, `wire`, `label`, `cost` are elementary. `plane`, `lift`, `profile`, `stretch` are **[OpenAI]** geometry. |

**The downstream ERH route uses the Euclidean price.** `AxisPriceField.of_pairs`, `AxisPriceCold.tight_extension` and `convert`, and `AxisPriceRadius.radius` all take `[Laws]` with `p : Price K Plane` and `p.d = dist`, and use `Laws.lift` and `Laws.profile`. So `plane` is load-bearing.

## The duality core is classical

`OAI/.../Tensor/Tropical/Separation.lean` (631 lines) imports **only Mathlib**. Its theorem `Compatible.iterates` is an abstract tropical comparison principle:

> Let A be a commutative monoid with a sup-distributive join. Let R be a compatible preorder (contains ≤, transitive, multiplicative, `sup_le`, `1 ≤ x`) with a power unit u (every x ≤ uⁿ). If every tropical price v (monotone, v(xy) = v x + v y, v(x ⊔ y) = max) has v x ≤ v y, then for every m there is j > 0 with R(x^{mj}, y^{mj}u^j).

The proof is the classical one:
1. Pass to the catalytic preorder.
2. Use Zorn's lemma to extend it to a total cancellative preorder that avoids the target comparison.
3. Normalize against the power unit with Archimedean slopes to get a real price.

This is the tropical form of **Strassen's spectral theorem** (1988) and of **Fritz's abstract Vergleichsstellensätze**. It contains no tensor geometry. My index search of Nick's repositories found no independent version.

**So the next concrete replacement is a clean-room Lean proof of this duality.** It would be written from the classical argument, not copied. That removes `compare` / `of_prices` from the OpenAI dependencies of the price chain.

## What would remain OpenAI-dependent after that

1. **`plane`:** the Euclidean (mean-width) arithmetic price. This is the heart of OpenAI's tensor geometry, and the ERH route needs it.
2. **NoCrossing**, through `obstruction`, or an independent proof of `RootedPrice.Obstruction`. The cylinder-crossing program has reduced this to dense, high-rank, mixed-shape lists.

In diversity language, the ERH route needs an arithmetic spectral diversity whose induced metric is Euclidean on the points it uses. Whether the route could get by with a **finite** Euclidean configuration, for example the 4 corners or our S₄ class-address points, rather than the whole plane is the question to check next in `AxisPriceField` and `AxisPriceRadius`. *Not yet checked.*
