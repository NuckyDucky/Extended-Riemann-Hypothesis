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

**Done (24 December): `lean/TropicalDuality.lean`.** This is our own proof, written from the classical argument and not from OpenAI's file:
- `binomial`: the tropical binomial inequality;
- `Compat.cat`, `cat_cancel`: the catalytic preorder;
- `Compat.impose`, `of_both`, `exists_total`: imposing one comparison, then Zorn;
- `cut_eq`, `cut_isPrice`: Archimedean cut prices, normalized so v(u) = 1;
- `cat_amortize`, `compare`.

`compare` has the same hypotheses and the same conclusion as **[OpenAI]** `Tropical.Compatible.iterates`. `lean/TropicalBridge.lean` derives OpenAI's exact statement, `oai_iterates`, from ours. Both files check with only `propext`, `Classical.choice` and `Quot.sound`.

**Consequence.** The tropical core of `of_prices`, and therefore of `nonTree`, is no longer an OpenAI theorem. What `nonTree` still takes from OpenAI is facts about OpenAI's arithmetic order: `Menu.compatible`, `coin_unit`, `coin_ne`, `Price.of_tropical` and `AsymptoticOrder.of_iterates`.

**What `nonTree` still takes from OpenAI, measured.** The arithmetic-order facts all live in **[OpenAI]** `TensorPrice/Composition.lean` (605 lines: `Dominated.tx`, `AsymptoticOrder.of_sub`, `trans`, `mul_right`, `union`, `of_iterates`). That file builds on `Duality.lean`, `Tensor.lean`, `Tensor.Price`, `WireGeometry.Defs` and `Flat.Profile`. Together they are the splicing calculus for short dual tests. Re-proving them for Nick's own short-test order (`CylinderRelation.Tests`) is a real project, not a lemma. It is arithmetic, not Euclidean geometry, so it is classical in kind.

**Second tropical theorem, also replaced (24 December).** **[OpenAI]** `Tropical.Compatible.extend` is used at `TensorPrice/Extension.lean:199`, in `stretch_finite` → `stretch` (the `Laws.stretch` field). It is a tropical extension theorem: a price with prescribed values on L and upper bounds on U. Our own proof is `ClassChebotarev.Tropical.extend` in `lean/TropicalDuality.lean`:
- `consistent_cat`: the catalytic start is consistent, by amortizing against the power unit.
- `not_both_bad`: imposing a ≤ b and imposing b ≤ a cannot both break consistency (binomial inequality).
- `exists_good`: Zorn over consistent cancellative preorders gives a total one.
- The cut price, rescaled so the positive constraint has its value, gives v = p on L and v ≤ q on U by rational squeezing (`nat_ratio_btwn`).

`lean/TropicalBridge.lean` now derives **both** OpenAI statements, `oai_iterates` and `oai_extend`. Every OpenAI name is fully qualified, and `#check` confirms the propositions match OpenAI's up to the order of implicit arguments. (The first version of the bridge, commit 735ba341, wrote `Tropical.IsPrice` unqualified; that name exists in both namespaces. This version removes the ambiguity.) Standard axioms only.

**So no theorem from OpenAI's `Tropical/Separation.lean` is needed any more anywhere in the price chain.**

## What would remain OpenAI-dependent after that

1. **`plane`:** the Euclidean (mean-width) arithmetic price. This is the heart of OpenAI's tensor geometry, and the ERH route needs it.
2. **NoCrossing**, through `obstruction`, or an independent proof of `RootedPrice.Obstruction`. The cylinder-crossing program has reduced this to dense, high-rank, mixed-shape lists.

### Quantifier check: does a price gap give back the obstruction? (24 December)

`IsPrice.tx` says: if `AsymptoticOrder {x} V` holds, then p x ≤ p y for some y in V. A price with p(cross) above every planar pairing therefore gives ¬AsymptoticOrder({cross}, stock). Unfolded, that is ¬AsymptoticSpan for **some** restricted, spectator-extended configuration z. In that form:
- **¬AsymptoticSpan:** some c and ε > 0 such that **for every finite alphabet**, DualBound fails **at infinitely many n**. The bad n may depend on the alphabet.
- **`Obstruction`:** **one** pair (A, D) such that **at infinitely many widths, every** admissible list fails to fit.

Nick's `direct` / `cannot_buy` prove Obstruction ⇒ ¬AsymptoticSpan(cross 1, stock). **No converse is proved anywhere in the repository** (searched: every `↔ RootedPrice.Obstruction` theorem has a counting, collision or separation form, not a price form). A converse would need two things:
1. reduce the restricted, spectator configuration z back to cross 1;
2. swap "for every alphabet, infinitely often" into "infinitely often, for every list".

So E ⇒ Obstruction is **not available** by unfolding definitions. That doesn't make it false; it is open.

In diversity language, the ERH route needs an arithmetic spectral diversity whose induced metric is Euclidean on the points it uses. Whether the route could get by with a **finite** Euclidean configuration, for example the 4 corners or our S₄ class-address points, rather than the whole plane is the question to check next in `AxisPriceField` and `AxisPriceRadius`. *Not yet checked.*
