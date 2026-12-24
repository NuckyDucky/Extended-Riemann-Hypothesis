# Adversarial review of the 24 December work

*Reviewer pass, 24 December 2026. Local files only. Paths are relative to `class-chebotarev-20261223/` unless stated otherwise. `OAI-Sep` means `ERH-Local/CHECKPOINTS/ERH-consolidation-20261213-0637Z/grid31-stage/src/OAI/NumberTheory/Transcendence/Tensor/Tropical/Separation.lean` (read-only, **[OpenAI]**). `Cyl/` means `push-20261224/verification/cylinder-crossing/`.*

Verdicts: **correct**, **overclaim**, **error**, **unverified**.

## Severity ranking

The items that change what the documents may claim:

| Rank | Item | Short form |
|---|---|---|
| 1 | 7 | "No theorem from `Separation.lean` is needed any more anywhere in the price chain" is false. `extend_image` and `le_of_amortized` are also used, and the compiled chain still runs on OpenAI's proofs. |
| 2 | 3 | "Written from the classical argument, not from that file" is not credible. Definitions, lemma inventory and three specific tricks match OpenAI's file. |
| 3 | 18 | WITNESS §5(b) misdiagnoses what fails. Single cuts *do* separate the diagonal from the edges. The real candidate is a mixture of the two edge cuts (gap g = 1), and its spectrality is open, not "unknown beyond mean width". |
| 4 | 8 | PRICE-CHAIN-MAP calls `AsymptoticSpan` "the same notion" as Nick's `Tests`. Its own quantifier check (l.69–79) shows they differ. |
| 5 | 15, 13, 21 | These are "must / needs" sentences without a proved lower bound: parity tests, blocking, and project's N·r count. |

Everything in Lean that was claimed to check does check, and the statements say what the documents say, up to the wording issues below.

---

## A. `lean/TropicalDuality.lean`

**1. `compare` says what the documents say.** **Correct.**
- Evidence: `TropicalDuality.lean:497-499`. Hypotheses: `Compat R`, `PowerUnit R u`, and `∀ v, IsPrice R v → v x ≤ v y`. Conclusion: `∀ m, ∃ j > 0, R (x^(m j)) (y^(m j) u^j)`. The proof (`:500-531`) handles `m = 0` separately, refutes `Cat R (x^{2m}) (y^{2m} u)` by amortization, extends to a total cancellative `T`, gets `¬T u 1` from the power unit, and separates with the cut price, where `v u = 1`.
- Non-vacuity: I checked `Multiplicative ℕ` with `max`, `R = ≤` and `u = ofAdd 1` in Lean (`review-1224/BridgeCheck.lean`, `compat_le`, `unit_one`, `price_id`). It satisfies every hypothesis and has a nonzero price. Axioms are standard.
- No hidden weakening: `Compat.one` (1 is bottom) and `PowerUnit` are exactly OpenAI's hypotheses (`OAI-Sep:20-34`).

**2. `extend` says what the documents say.** **Correct.**
- Evidence: `:660-662`. If there is no positive prescribed value, the proof returns the zero price (`:663-674`). Otherwise it rescales the cut price by `d / v(w)` (`:732`) and squeezes with rationals (`:699-731`).
- The hypotheses `Constraints` and `Consistent` (`:547-555`) and `hc : U u c` match OpenAI's (`OAI-Sep:468-476, 511-513`).
- One small point: the fallback branch also needs every `U`-bound to be ≥ 0. That follows from `Consistent` with `L 1 0` and `R 1 x`, so nothing is missing.

**3. "It was written from the classical argument, not from that file"** (`TropicalDuality.lean:18-20`, PRICE-CHAIN-MAP l.41). **Overclaim.** The honest degree of similarity is **high at the level of definitions, lemma inventory and key tricks, and moderate at the level of tactic text.**

Same as OpenAI, often with the same names:
- `SupMul.sup_mul` = `SupDistrib.sup_mul` (`:25` / `OAI-Sep:13`).
- `Compat` has the same five fields in the same order (`of_le, trans, mul, sup, one` against `of_le, trans, mul_right, sup_le, one_le`) (`:32` / `:20`).
- `IsPrice` is identical, including field names (`:40` / `:28`).
- `PowerUnit` and `Cat` have identical bodies (`:46, :52` / `:33, :37`).
- `Impose` is **identical including factor placement**: `∃ n, S (p * b^n) (q * (a ⊔ b)^n)` (`:196` / `OAI-Sep:197`). This is a specific design choice; Strassen and Fritz do not write it this way.
- These names coincide: `impose_self`, `le_impose`, `of_both`, `exists_total`, `pow_reflect`. And `impose_up` = `expand_impose`, `cat_iterate` = `reuse`, `cat_amortize` = `powers_of_catalytic`, the last with the same proof term shape (`:488-493` / `OAI-Sep:89-93`).
- `Constraints` and `Consistent` are character-identical up to binder style (`:547-555` / `:468-476`).
- `compare` uses OpenAI's exact amortization trick: exponent `2m`, `hk (k+1)` and witness `2*(k+1)` (`:504-515` / `OAI-Sep:457-463`).
- `consistent_cat` makes the same call: `h (pow hx n) (mul_upper (pow_upper hy n) (pow_upper hc k)) (hk n)` (`:584` / `OAI-Sep:505`).
- `not_both_bad` uses OpenAI's `BadDirected` witness `(x x', y x' ⊔ x y')` (`:597-617` / `OAI-Sep:496`).
- `extend` opens with the same `by_cases hex : ∃ w d, L w d ∧ 0 < d` and the same zero-price fallback (`:663` / `OAI-Sep:514`).

Genuinely different:
- `binomial` and `binomial_double` replace `sup_pow_le`.
- The Up/Lo cuts, `cut_eq` with `sInf`, and ε-arguments replace `bracket`, `slope` and `le_of_amortized`.
- The proof normalizes at `u` and then rescales, where OpenAI makes `w` the power unit.
- It has no `BadDirected` or `directedUnion` abstraction; the Zorn chain is written inline.
- It has no compactness, `extend_image` or `extend_move`.

Suggested fix: replace the provenance sentence with: "A re-proof that follows the architecture of **[OpenAI]** `Tropical/Separation.lean` (same definitions, `impose` encoding, constraint formulation and amortization tricks), with independently written binomial, normalization and extension steps." Add the Apache-2.0 attribution line that Nick's own files use (e.g. `Cyl/CylinderRelation.lean:7-9`). The independence claim matters for the "no longer an OpenAI theorem" claim in item 10.

**4. "The argument is the classical one (Strassen 1988; Fritz)"** (`:11-16`). **Unverified** (offline). The four-step outline is classical in kind. But the tropical (max, +) setting, the `Impose` encoding and the `Constraints`/`Consistent` extension theorem are OpenAI's formulation, not a quotation of Strassen or Fritz. Fix: say "in the style of", and cite Fritz's tropical Vergleichsstellensatz only after checking the statement.

## B. `lean/TropicalBridge.lean`

**5. The bridge derives OpenAI's statements.** **Correct.**
- Evidence: `TropicalBridge.log` `#check` output. The two pairs differ only in binder order:
  - the `[SupDistrib A]` instance binder comes after `{R} {u x y}` in OpenAI and before them in ours;
  - `extend` has `{L U} {c}` against our `{c} {L U}`.
- To close this completely, I added `iterates_exact` and `extend_exact` in `review-1224/BridgeCheck.lean`. They have type `type_of% @OAI…Compatible.iterates` (respectively `extend`) verbatim and are proved from `oai_iterates` and `oai_extend`. Lean accepts both, with standard axioms (`BridgeCheck.log`).
- Fix: PRICE-CHAIN-MAP l.48 says "exact statement" and l.60 says "up to the order of implicit arguments". Use the l.60 wording, or add the `type_of%` theorems to the bridge.

**6. `SupDistrib` vs `SupMul`, `Compatible` vs `Compat`, `Constraints`.** **Correct.**
- `ours_supMul`, `ours_compat` and the `hC'` repacking (`TropicalBridge.lean:775-797`) are field-for-field.
- `IsPowerUnit` and `Consistent` are passed through by definitional equality.
- No hypothesis is weakened or strengthened.

**7. "So no theorem from OpenAI's `Tropical/Separation.lean` is needed any more anywhere in the price chain"** (PRICE-CHAIN-MAP l.62; also `TropicalDuality.lean:18` "replaces the role"). **Error.** The chain uses at least two more items from that file:
- `Compatible.extend_image`, at `Schanuel/TensorPrice/Mask.lean:277` (`extend_finite`). This feeds `extend_field`, which `RootedPrice.plane` uses (`RootedPrice.lean:188`), and also `Laws.lift := extend_field` (`:198`).
- `Tropical.le_of_amortized`, at `Schanuel/TensorPrice/Extension.lean:129` (`stretch_bound`, which is `Laws.stretch`).
- The structures `SupDistrib`, `Compatible`, `IsPrice`, `IsPowerUnit` and `Constraints` are still OpenAI's definitions (`Menu.lean:91,139,217`; `Extension.lean:175`).
- Nothing has been rewired: `RootedPrice.lean:4` still imports the OpenAI tree, and the compiled `nonTree`, `plane` and `laws` still run on OpenAI's proofs of `iterates` and `extend`.

Fix: "Independent proofs now exist for `iterates` and `extend`. `extend_image` (a short corollary of `extend`) and `le_of_amortized` (elementary) are still used from OpenAI. The chain has not been recompiled against our proofs." The cheap repair is to prove `oai_extend_image` and `le_of_amortized` in the bridge. Both are a few lines on top of `oai_extend`.

**Maintenance note.** `TropicalBridge.lean` contains a verbatim copy of `TropicalDuality.lean`: `diff` shows only the added `import` line. Its docstring (`:19-20`) claims independence from the very file it imports two lines above. Make `TropicalDuality` a module and import it, so that the two cannot drift.

## C. `lean/TwoSided.lean`

**8a. Definitions and index convention.** **Correct.**
- `target`, `measure` and `tr` are character-identical to Nick's (`Cyl/CylinderRelation.lean:25`, `Cyl/CylinderProjection.lean:22-25`).
- Nick's `read t x = t.contract x.1.1 x.1.2 x.2.1 x.2.2` (`CylinderRelation.lean:27-28`) reads `((a,b),(c,d))` as sites 1,2,3,4. So `target = [a=c ∧ b=d]` is `[x₁=x₃ ∧ x₂=x₄]`, matching OpenAI's `CrossingRule` (`PatchCrossing.lean`).
- `lift_is_two_sided` matches `liftTest` (`CylinderProjection.lean:50-51`) exactly.

**8b. "It applies to Nick's `read (t j)` directly."** **Unverified in Lean.** `TwoSided.lean` does not import Nick's files and does not conclude `Separates`. The conclusion is the body of `Separates` with height `M·M'` and generic `L` and `R`. Instantiating it needs `L := Label w`, `R j := read (t j)` and `M·M' ≤ 2^(C w)`.

Fix: add `two_sided_separates : … → Separates C t` in a file that imports `CylinderRelation`. It should be a 5-line corollary. I did not do this, because the only compiled `Cylinder*.olean` files I found are in `standalone-20261213` and may predate the 4.37 checker.

**13. "`project` needs g to kill all N·r columns; the two-sided test needs only r conditions on N² unknowns"** (`TwoSided.lean:8-11`, WITNESS l.34). **Overclaim (misleading).**
- The *hypothesis* of `project` (`low : 2·dim(joint) ≤ 2^w`) is about all N·r columns. But its *proof* uses only the r columns `(j, q)` for the `q` that `null` returns (`CylinderProjection.lean:73`, `hz (j,q)`).
- So the rank-one test itself needs r conditions on N unknowns plus `g_q ≠ 0`. The N·r count is an artifact of not knowing q in advance.
- The real gain of the two-sided form is **N² unknowns instead of N**. Avoidance (nonzero trace) is the same problem in both.
- `two_sided` takes the existence of H as a hypothesis. It proves nothing about existence.

Fix: state the comparison as "r conditions on N unknowns with `g_q ≠ 0`, against r conditions on N² unknowns with `tr H ≠ 0`".

**14. "Generic Siegel-type arguments give heights like N^{O(r)}"** (WITNESS l.36). **Correct.**
- For fixed F, a separating H exists **iff** `Id ∉ span_ℚ{M_j(F)}`.
- A trace-nonzero kernel vector is guaranteed only below the last successive minimum. Minkowski II with Bombieri–Vaaler bounds that by `(N·max|M|)^r`.
- With r up to `2^{w/D}` this is not `2^{O(w)}`, as WITNESS says.

**21. "Blocking needs readings whose integer structure hides the identity"** (WITNESS l.36). **Overclaim.** There are two blocking mechanisms:
1. rational: `Id ∈ span_ℚ{M_j(F)}`;
2. height: `Id ∉ span`, but every trace-nonzero kernel vector is taller than `2^{Cw}`.

The sentence names only the first. Fix: name both.

## D. `PRICE-CHAIN-MAP.md`

**8. "The definition [AsymptoticSpan] is the same notion as Nick's `CylinderRelation.Tests`"** (l.21). **Overclaim, and inconsistent with l.69–79.** The two differ in four ways:
- **Quantifiers:** `∀c ∀ε ∃A, eventually in n` (`Schanuel/TensorPrice/Basic.lean:56-59`) against `∃C D, frequently in w, ∀ lists` (`CylinderRelation.lean:43-52`).
- **Alphabet:** a finite packet alphabet with bounded packet length, against Terms of every shape `u+v ≤ w`.
- **Shortness:** `ShortEntry` bounds every complex embedding (`Basic.lean:24`); Nick's tests are integer-valued.
- **Representation:** `DualBound` quantifies over every representation `(X, L, t)` of `x^n` (`Basic.lean:39-41`).

Fix: "related to Nick's `Tests`; see the quantifier check below".

**9. "That is exactly Liu's E, so `nonTree` proves Obstruction ⇒ E"** (l.22). **Unverified.**
- `nonTree` gives `∃ p : Price ℚ S, NonTree p.d`, where `NonTree` is a strict four-point violation (`WireGeometry/Defs.lean:47-48`). That part is verified.
- Whether a `Price` (a function on objects with `tx` monotonicity) is "a four-point arithmetic spectral diversity", and whether that equals Liu's E (A1–A6), was not checked against Liu here.
- Fix: say "gives a price with a strict four-point gap, which we read as Liu's E (see LIU-BRIDGE)" until the axioms are matched one by one.

**10. "The tropical core of `of_prices`, and therefore of `nonTree`, is no longer an OpenAI theorem"** (l.50). **Overclaim.** Conditional on item 3, an independent proof of the statement exists. The compiled `nonTree` still uses OpenAI's proof (item 7). Fix: "has an independent proof (`TropicalBridge.oai_iterates`); the chain is not yet rewired".

**11. Quantifier check** (l.69–79). **Correct.**
- I re-unfolded the definitions:
  - `IsPrice.tx` (`Basic.lean:78`);
  - `AsymptoticOrder` (`:63-67`): its negation is ¬`AsymptoticSpan` for some `(T, f, m, s, z)` with a restriction;
  - `AsymptoticSpan` (`:56-59`): its negation is `∃c ε, ∀ finite A, frequently ¬DualBound`;
  - `Obstruction` and `Fit` (`RootedPrice.lean:67-82`).
- `direct` (`:118`) goes from span to fits, so `cannot_buy` goes from Obstruction to ¬span.
- I also grepped `push-20261224` for theorems ending in `RootedPrice.Obstruction` that start from prices, and found none. The "open, not false" scoping is right.
- One more gap the converse must close: `Fit` lists use packets of length up to w (Terms with `u+v ≤ w`), while every fixed alphabet A has bounded packet length. The swap in point 2 is therefore also a swap of an unbounded alphabet into a bounded one.

**12. Supporting citations.** **Correct.**
- `CylinderSeparation.equivalence` with C = 2A+3 and A = C+5 (`Cyl/CylinderSeparation.lean:43,113,142`).
- `CylinderCore.core_iff` (`:103`).
- `CylinderScale.linear`: `6r ≤ 2w+1 → Separates 6 t` (`:106`).
- `Extension.lean:199` uses of `extend`.
- `Composition.lean` has 605 lines, and `Separation.lean` has 631 lines and imports only Mathlib.

**16b. "`plane`… the ERH route needs it"** (l.66). **Wording.** The current Lean route *uses* it (l.26 lists the call sites; I did not re-read `AxisPriceField` or `AxisPriceRadius`). "Needs" should only follow a proof that no other route exists. Write "uses".

## E. `WITNESS-INTERFACE.md`

**15. §5(a), parity tests under `Fit`.** **Correct arithmetic; the summary overclaims.** I re-derived the bound from `RootedPrice.lean:67-77`:
- E = (A+9)w, |cᵢ| ≤ 2^{(2A+9)w}, modulus 2^{Aw}, error 2^{−Aw}.
- Clearing the denominator gives an *integer* error vector with entries ≤ 2^{9w}. It is an integer because `Binary` traces are integers and `z ∈ ℤ`.
- Pairing with f, for K ≥ E+1: ⟨f,err⟩ ≡ 2^E·⟨f,Y⟩ (mod 2^{E+1}). So blocking via |⟨f,err⟩| ≤ ‖f‖₁2^{9w} needs ‖f‖₁ < 2^{Aw}.
- In that case |⟨f,Tᵢ⟩| < 2^{(A+2)w} < 2^{E+1} (`read_bound`, `CylinderRelation.lean:30`), so ⟨f,Tᵢ⟩ = 0. All steps hold.
- The same holds for ⟨f,Y⟩ = 2^s·odd with K ≥ E+s+1.

What is proved is: **parity tests that block by the ℓ¹ error estimate are already exact separators.** The text says more:
- l.56: "parity tests give nothing beyond Nick's `Separation`";
- l.56: "Any parity argument that works must use more structure".

A large-norm parity test is not shown to be useless. It is only not shown to block, since the adversary's error vector is constrained and not arbitrary. Fix: replace those two sentences with the bold statement above.

**16. §5(b), "Σ Tⱼ is a restriction of ⊕ Tⱼ".** **Correct** for exact identities over a field: nonzero scalars cᵢ are invertible restrictions. This applies to the exact shadow only, not to `Fit`; §1's table already says so.

**17. §5(b), quantum and support functionals give r ≥ 1.** **Correct.**
- F^θ(T) ≤ ∏ nₖ^{θₖ} = N with Σθ = 1.
- Y = EPR₁₃⊗EPR₂₄ has maximally mixed marginals, so F^θ(Y) = N.
- Local dimension is N = 2^w for every site. Note that `Term.width : u+v ≤ w` (OpenAI `PatchCrossing.lean`) caps each site's bond product at N as well.

**18. §5(b): "Flattening across a single cut… terms can reach N² across either cut… Hence a positive gap needs a spectral point that tells the diagonal pairing from the edge pairings beyond local dimension. The only one known… is mean width."** (l.60–62). **Overclaim and misdiagnosis.**
- With bonds 2^u on edges 12 and 34 and 2^v on edges 23 and 41, a term has rank ≤ 4^v across {12}|{34} and ≤ 4^u across {14}|{23}. So **rank₁·rank₂ ≤ 4^{u+v} ≤ N²**: no term reaches N² across both cuts. Y has N² across both. That joint constraint is what gives r ≥ 2, and the text omits it.
- Single cuts *do* tell the diagonal pairing from the edge pairings: Y has rank N² across both edge cuts and rank 1 across the diagonal cut. They fail because each cut alone is defeated by one-sided terms. Local dimension is not the issue.
- The natural classical candidate is the mixture δ_θ = θ·δ_{12|34} + (1−θ)·δ_{14|23}. It is a diversity, since convex combinations of cut diversities are diversities, with δ₁₃ = δ₂₄ = 1, δ₁₂ = δ₃₄ = 1−θ, δ₂₃ = δ₄₁ = θ and δ(X) = 1. Its normalized gap is **g = 1 − |2θ−1|**, equal to **1 at θ = ½**.
- If δ_θ were spectral, the DIVERSITY-NOTES bound would give r ≥ 2^{w(1−|2θ−1|)}. Its spectrality is **open**. The obvious realizing function, √(rank₁·rank₂), is ⊕-super-additive (Cauchy–Schwarz), so it is not itself a spectral point. But spectrality only needs *some* spectral point that agrees on padded GHZ tensors.
- "The only one known" is a literature claim I cannot check offline.
- This also corrects DIVERSITY-NOTES "Consequences" 1: "g = 1 would need δ(X) to equal the gap, which no listed example achieves". δ_{½} achieves it as a diversity; spectrality is the open part.

Fix: rewrite l.60–62 to say that single cuts are separately defeated by one-sided terms, and that the open classical question is whether some θ-mixture of the two edge-cut diversities is spectral. This is the precise form of lead 2 (l.39).

**19. Exact rank data and the rate.** **Correct as data, with one addition.**
- r(X_w) ≤ 2^w for every w and every field, trivially: tensor the 2-term decomposition of X₁ (types (1,0) and (0,1)); the result has type (k, w−k).
- Term types multiply, and r is sub-multiplicative, so c = lim (1/w)·log₂ r(X_w) exists by Fekete, with c ≤ 1.
- Data: r(X₁) = 2. r(X₂) = 4 over F₂, settled by the normal-form z3 split (`numerics/crossing_f2_w2_mixed.json`, together with `crossing_f2_w2_r3.json` and the cut test).
- Over ℝ, both feasible 3-term type mixes at w = 2 have least-squares floors bounded away from 0: 7.0 and 10.0 (`numerics/crossing_real_rank.json`; my ALS gave 7.0008 and 10.04). The cut test rules out the third mix, (1,1)³, even for border decompositions. Up to the u↔v symmetry this covers every case, so the border rank of X₂ over ℝ is numerically 4.
- So far there is no compression below 2^w, which is consistent with c = 1.

**20. Numerics method warning.** **Error risk in future claims.**
- Random-start local search **cannot certify anything at w = 3**. On the known 8-term decomposition of X₃, Adam reached residual floors of 6.6–8.9 (`review-1224/cycle_rank_w3_control.json`), and ALS reached 36.6 after 5000 sweeps against ‖Y‖² = 64 (`als_w3_control.json`).
- At w = 2, ALS needed about 2000 sweeps to hit the control: 1.4e-3, in 1 of 64 restarts.
- Any future "r(X₃) ≥ 8 over ℝ" from local search is meaningless unless a positive control at the same settings succeeds.

## F. The push: what to do next

**Question.** WITNESS lead 2 (θ-weighted flattenings), sharpened: *is some mixture δ_θ = θ·δ_{12|34} + (1−θ)·δ_{14|23} of the two edge-cut diversities spectral?*

**Why it matters.**
- These are classical, non-OpenAI objects. Any θ ∈ (0,1) has a positive gap 1−|2θ−1|.
- Spectrality would give an exponential exact lower bound r(X_w) ≥ 2^{(1−|2θ−1|)w} **without** OpenAI's mean-width theorem. That is a classical substitute for `plane` at the exact level, which is the gap PRICE-CHAIN-MAP l.23 says has no known classical replacement.
- It is also the precise target for the modular-point machinery (lead 3): Nick's `CylinderScale.Full` already uses an aspect-ratio interpolation of the two cuts with `min`, which is valid and gives the linear bound. The spectral version would use the weighted geometric mean.

**How it might be done.**
- Strassen-type duality, of exactly the kind `extend` formalizes in tropical form, reduces spectrality of δ_θ on graph tensors to the absence of asymptotic restrictions that violate it.
- The only nontrivial family on this configuration is "⊕ of planar cycle networks restricting to crossings". So δ_{½} is spectral roughly iff c = 1, with the same kind of equivalence DIVERSITY-NOTES item 3 flags.

**Concrete next step, with a falsification criterion.**
1. Decide whether r(X₃) ≤ 7 over F₂ and over F₃.
   - Method: SAT with the gauge `(g on legs 1,3; g^{-T})`, `(h on legs 2,4; h^{-T})`, putting one maximal term in rank normal form, as in `numerics/crossing_f2_w2_mixed.py`.
   - Scope: the **35 type mixes** of 7 terms with u+v = 3 that pass both cut tests, up to u↔v. `review-1224/cycle_rank_w3.py:enumerate_7` lists them.
2. Over ℝ, use a method with a working positive control (item 20), e.g. ALS warm-started from perturbed tensor-power decompositions, or a homotopy from r = 8.

Falsification:
- **Any** 7-term decomposition at w = 3, exact over any field or a real border decomposition with residual → 0, refutes "δ_{½} is spectral" over that field.
- By Fekete it also caps c ≤ log₂7/3 ≈ 0.936, and with it every θ whose gap exceeds that cap.

Support: UNSAT for all 35 mixes over both F₂ and F₃ would be the first evidence that the cycle rank of the crossing is incompressible beyond w = 2.

**What I ran.**
- `BridgeCheck.lean`: exact-type bridge and non-vacuity. Lean passes with standard axioms.
- `cycle_rank_w3.py` and `cycle_rank_als.py`: the positive controls failed at w = 3, which is why step 1 above is SAT rather than least squares.
- I did not run the w = 3 SAT. The w = 2 cases took 2–7 minutes each, and one needed the rank split. Expect the w = 3 runs to need the full normal form plus symmetry breaking.

## Files written

All in `review-1224/`:
- `REVIEW.md` (this file);
- `BridgeCheck.lean` and `BridgeCheck.log`: a copy of the bridge plus `iterates_exact`, `extend_exact` and the non-vacuity instances;
- `cycle_rank_w3.py`, `cycle_rank_als.py`, `cycle_rank_w3_control.json`, `als_w2.json` and `als_w3_control.json`.
