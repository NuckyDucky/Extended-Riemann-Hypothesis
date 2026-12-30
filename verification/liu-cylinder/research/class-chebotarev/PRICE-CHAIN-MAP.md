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
| `direct`, `cannot_buy` | Obstruction ⇒ ¬AsymptoticSpan(cross 1, stock) | Nick's `AxisResidue.dyadic`. **[OpenAI]** definition of `AsymptoticSpan`: x^n is spanned if every short integral dual vector (entries integral, every embedding ≤ 2^{cn}) that kills ≤ 2^{εn} packet words also kills x^n | The crossing is outside the **arithmetic** asymptotic span | Already Nick's proof. The definition is *related* to Nick's `CylinderRelation.Tests` but differs in quantifiers, alphabet, shortness (all embeddings) and representation; see the quantifier check below |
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

**Re-proved (24 December): `lean/TropicalDuality.lean`.** A re-proof that *follows the architecture of* **[OpenAI]** `Tropical/Separation.lean`. It was written after reading that file's definitions, statements and lemma list, and keeps the same definitions, the same `Impose` encoding and the same amortization and pairing tricks; it is **not clean-room** (Apache-2.0 attribution in the file header). Written separately: the binomial lemma, the cut prices, normalization at u then rescaling. (Reviewer item 3, `review-1224/REVIEW.md`.) Its parts:
- `binomial`: the tropical binomial inequality;
- `Compat.cat`, `cat_cancel`: the catalytic preorder;
- `Compat.impose`, `of_both`, `exists_total`: imposing one comparison, then Zorn;
- `cut_eq`, `cut_isPrice`: Archimedean cut prices, normalized so v(u) = 1;
- `cat_amortize`, `compare`.

`compare` has the same hypotheses and the same conclusion as **[OpenAI]** `Tropical.Compatible.iterates`. `lean/TropicalBridge.lean` derives OpenAI's exact statement, `oai_iterates`, from ours. Both files check with only `propext`, `Classical.choice` and `Quot.sound`.

**Consequence.** The tropical core of `of_prices` now has a second, adapted proof in our files. The compiled chain has **not** been rewired: `RootedPrice` still imports OpenAI's tree, and `nonTree` still runs on OpenAI's proof. What `nonTree` still takes from OpenAI is facts about OpenAI's arithmetic order: `Menu.compatible`, `coin_unit`, `coin_ne`, `Price.of_tropical` and `AsymptoticOrder.of_iterates`.

**What `nonTree` still takes from OpenAI, measured.** The arithmetic-order facts all live in **[OpenAI]** `TensorPrice/Composition.lean` (605 lines: `Dominated.tx`, `AsymptoticOrder.of_sub`, `trans`, `mul_right`, `union`, `of_iterates`). That file builds on `Duality.lean`, `Tensor.lean`, `Tensor.Price`, `WireGeometry.Defs` and `Flat.Profile`. Together they are the splicing calculus for short dual tests. Re-proving them for Nick's own short-test order (`CylinderRelation.Tests`) is a real project, not a lemma. It is arithmetic, not Euclidean geometry, so it is classical in kind.

**Second tropical theorem, also re-proved (24 December).** **[OpenAI]** `Tropical.Compatible.extend` is used at `TensorPrice/Extension.lean:199`, in `stretch_finite` → `stretch` (the `Laws.stretch` field). It is a tropical extension theorem: a price with prescribed values on L and upper bounds on U. Our adapted re-proof (same provenance as above) is `ClassChebotarev.Tropical.extend` in `lean/TropicalDuality.lean`:
- `consistent_cat`: the catalytic start is consistent, by amortizing against the power unit.
- `not_both_bad`: imposing a ≤ b and imposing b ≤ a cannot both break consistency (binomial inequality).
- `exists_good`: Zorn over consistent cancellative preorders gives a total one.
- The cut price, rescaled so the positive constraint has its value, gives v = p on L and v ≤ q on U by rational squeezing (`nat_ratio_btwn`).

`lean/TropicalBridge.lean` now derives **both** OpenAI statements, `oai_iterates` and `oai_extend`. Every OpenAI name is fully qualified, and `#check` confirms the propositions match OpenAI's up to the order of implicit arguments. (The first version of the bridge, commit 735ba341, wrote `Tropical.IsPrice` unqualified; that name exists in both namespaces. This version removes the ambiguity.) Standard axioms only.

**Correction (reviewer item 7).** An earlier version of this line said no theorem from OpenAI's `Tropical/Separation.lean` was needed any more in the price chain. **That was false.**
- `Compatible.extend_image` is used at `Mask.lean:277` (`extend_finite` → `extend_field` → `RootedPrice.plane` and `Laws.lift`).
- `Tropical.le_of_amortized` is used at `Extension.lean:129` (`stretch_bound`).
- The structures (`SupDistrib`, `Compatible`, `IsPrice`, `IsPowerUnit`, `Constraints`) are OpenAI's definitions.
- No part of the compiled chain has been rewired to our proofs.

What was true before the clean-room run: our files contained adapted proofs of OpenAI's `iterates` and `extend` statements only.

**Clean-room re-proof (24 December): all four tropical statements.** `../cleanroom-tropical/CleanTropical.lean` (namespace `CleanRoom.Tropical`, Mathlib only) was written by a fresh agent from `SPEC.md`, which contains the statements and the literature but no proof. The agent could not see OpenAI's file or our adapted re-proof. It proves:
- Theorem C (comparison; gives `Compatible.iterates`);
- Theorem E (constrained extension; gives `Compatible.extend`);
- Theorem I (extension along a join-preserving monoid map; gives `Compatible.extend_image`);
- Lemma A (amortization; gives `le_of_amortized`).

The proof follows Fritz, *Abstract Vergleichsstellensätze I* (arXiv:2003.13835): an idempotent polynomial identity (Lemma 5.1), one-step extensions with a multiplier (Lemmas 6.3–6.4), Zorn plus totality (Prop. 6.5, Thm. 6.6), and an explicit rate functional (cf. Thm. 4.2).

`lean/CleanRoomBridge.lean` states each of the four OpenAI theorems as `type_of%` of the OpenAI declaration, so Lean itself checks that the statements match. It proves them from the clean-room theorems alone. Checks:
- Both files check with only `propext`, `Classical.choice` and `Quot.sound`.
- CI group `cleanroom-tropical` passed (run 51563040830).
- A dependency walk shows the bridge reaches OpenAI's definitions and structure fields, but no OpenAI proof.

**Provenance review** (`../cleanroom-tropical/review/COMPARISON.md`, 18 findings): **clean-room, with the interface fixed by OpenAI's statements.**
- 5 shared declaration names, against 14 for the adapted file.
- 6 verbatim lines out of 589, all generic.
- None of OpenAI's distinctive choices appears: catalytic closure, `impose`, binomial cancellation, `BadDirected` over all relations, `slope`/`normalize`, the `2m`/`k+1` amortization.
- The one shared trick, combining violated constraints as (s₁s₂, t₁s₂ ⊔ s₁t₂), is forced by the U-closure hypotheses in the statement.
- The spec leaked no proof design. It did reveal that an amortization lemma suffices (Lemma A, a mild steer), and it misattributed one paper: "A generalization of Strassen's theorem on preordered semirings" (Order 2022) is by **Péter Vrana** (arXiv:2003.14176), not Fritz. The agent caught this and did not use that paper.

**Still not rewired.** The four statements now have proofs independent of OpenAI's tropical file. But their callers (`Menu.compare_of_unit`, `Extension.lean:129,199`, `Mask.lean:277`) are themselves OpenAI files, so the compiled chain still runs on OpenAI's proofs. Rewiring means replacing those callers. The clean-room result settles the logical question: no step of the price chain needs OpenAI's tropical *proofs*.

## What would remain OpenAI-dependent after that

*Measured in Lean (24 December), see `CHAIN-ANATOMY.md`.*
- `plane` reaches 1053 OpenAI theorems. Its tensor input is a construction, the shifted two-cut decomposition built with the fermion books, plus metric geometry. It uses no lower bound besides the non-tree price.
- OpenAI's NoCrossing (3110 theorems) is planarization, compression and diagonalization, and reaches no spectral module.

0. **The short-test order calculus** (`Composition.lean`, `Duality.lean`, `Tensor.lean`; about 1,780 lines). It is arithmetic and classical in kind, and is the next candidate for the clean-room process.
1. **`plane`:** the Euclidean (mean-width) arithmetic price. This is the heart of OpenAI's tensor geometry, and the ERH route needs it. Per `LITERATURE-1224.md`, every exponential crossing bound in the recent literature rests on this one input. Bulgaru's "spectral plane book", Zhu–Ren–Liu's spectral points and Chen's ATG are all forms of it.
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
