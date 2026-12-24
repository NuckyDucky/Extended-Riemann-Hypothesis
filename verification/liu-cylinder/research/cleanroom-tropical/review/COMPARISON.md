# Provenance comparison: clean-room tropical proofs vs [OpenAI] `Tropical/Separation.lean`

Adversarial review, 24 December 2026. Local only: no network, no git, no Lake.

## Files and abbreviations

| Tag | File | Lines |
|---|---|---|
| **OAI** [OpenAI] | `~\ERH-Local\CHECKPOINTS\ERH-consolidation-20261213-0637Z\grid31-stage\src\OAI\NumberTheory\Transcendence\Tensor\Tropical\Separation.lean` | 631 |
| **Dual** (adapted re-proof) | `~\ERH-Link\class-chebotarev-20261223\lean\TropicalDuality.lean` | 774 |
| **Clean** (clean-room re-proof) | `~\ERH-Link\cleanroom-tropical-20261224\CleanTropical.lean` | 944 |
| **Bridge** | `~\ERH-Link\class-chebotarev-20261223\lean\CleanRoomBridge.lean` | 999 |
| **SPEC**, **NOTES** | `~\ERH-Link\cleanroom-tropical-20261224\SPEC.md`, `NOTES.md` | 72, 138 |
| **Transcript** | `~\.claude\projects\C--Users-nucky-ERH-Link\6af2ce7c-2fc0-4eaf-87da-52e55f6904b7\subagents\agent-a60aa6aeacb3252ce.jsonl` (the clean-room agent's own session record) | 323 records |

Files I wrote, all in this `review\` folder: `Review_CleanTropical.lean` and `Review_CleanRoomBridge.lean`, which are byte copies, with their `.log` files, and `Review_BridgeDeps.lean` and `.log`, which hold the dependency audit in item 14.

---

## A. Similarity of Clean to [OpenAI]

### Summary numbers

- **Declaration names.** OAI has 54 declarations, Clean 56 and Dual 56, counting the last name component of each `theorem`, `lemma`, `def`, `structure`, `class` and `inductive`.
  - OAI ∩ Clean has 5 names: `IsPrice`, `IsPowerUnit`, `refl`, `mul_left`, `bracket`.
  - OAI ∩ Dual has 14 names: `Consistent`, `Constraints`, `exists_total`, `extend`, `impose`, `impose_self`, `IsPrice`, `le_impose`, `mul_left`, `of_both`, `pow`, `pow_mono`, `pow_reflect`, `refl`.
- **Verbatim lines.** I counted code lines of at least 25 characters, whitespace-normalized and excluding comments. Of 589 such lines in Clean, 6 occur verbatim in OAI:
  - the conclusion of Theorem C, copied from SPEC;
  - `| zero => rw [pow_zero, pow_zero]; exact hR.refl _`;
  - `import Mathlib.Order.Zorn`;
  - `obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h`;
  - `omit [SemilatticeSup A] in`;
  - `variable {A : Type*} [CommMonoid A] [SemilatticeSup A]`.

  All six are generic Lean or statement text.

### 1. Definitions: same interface, different packaging

| Notion | [OpenAI] OAI | Clean | Class |
|---|---|---|---|
| Distributivity | `class SupDistrib` with field `sup_mul` (OAI:13-14) | `def SupMulDistrib`, an explicit hypothesis `hD`, not a class (Clean:29-30) | (i) The statement comes from SPEC (D), SPEC:15. The packaging differs. |
| Relation axioms | `structure Compatible`, fields `of_le, trans, mul_right, sup_le, one_le` (OAI:20-25) | `structure RelAxioms`, **same five field names, same order** (Clean:33-44) | Order: (i), from SPEC (R1)–(R5), SPEC:18-22. Names: not in SPEC; see item 8. |
| Power unit | `IsPowerUnit R u := ∀ x, ∃ n, R x (u^n)` (OAI:33-34) | Same name and body (Clean:47-48) | (i) SPEC:24 says "**power unit**" and gives the body. |
| Price | `IsPrice`, fields `mono, mul, sup` on `A` (OAI:28-31) | `IsPrice` over `[Mul B] [Max B]`, fields `mono, map_mul, map_sup` (Clean:52-58) | (i) The name and (P1)–(P3) come from SPEC:26-29. Two of three field names differ. |
| Catalytic closure | `catalytic R x y := ∃ c, R (x*c) (y*c)` (OAI:37-38) | **None.** The nearest object is the conclusion `∃ z, R (s*z) (t*z)` of `Ext.dichotomy` (Clean:364). | Different |
| Cancellative and total orders | `CancelOrder`, `TotalOrder` (OAI:161-165) | **None.** Totality is a hypothesis in `exists_total_ext`, and `TotalSetup` adds a non-degeneracy field `nd` (Clean:485-489). | Different |
| Adjoining a ≤ b | `impose R a b x y := ∃ n, R (x * b^n) (y * (a ⊔ b)^n)` (OAI:197-198) | `Ext R a b s t := ∃ w p q r, Tri a b p q r ∧ R (s*w) p ∧ R q (t*w)`, built on the inductive join-polynomial predicate `Tri` (Clean:203-209, 324-325) | Different. Clean follows Fritz AV I Lemma 6.3(a); see item 11. |
| Directedness of bad pairs | `BadDirected bad := … ∀ S, Compatible S → (S x y ∨ S a b) → S p q` (OAI:278-280) | Hypothesis `hcomb` of `exists_total_ext`, with explicit witnesses `R s (s1^n * w) ∧ R (t1^n * w) t` (Clean:409-411), plus a new `hasymp` (Clean:412) | Same role, different formulation; see item 5. |
| Constraints | `structure Constraints` and `def Consistent` (OAI:468-476) | Seven unbundled hypotheses of `theoremE` (Clean:733-740) | (i) These are SPEC:38-45, verbatim conditions. |

### 2. Lemma inventory and order

- **[OpenAI] OAI order:**
  1. `Compatible` basics: `refl, mul_left, mul, sup, le_mul_right, pow, pow_mono, prod, reuse, powers_of_catalytic`.
  2. Price basics, closedness and compactness of prices.
  3. `catalytic_cancelOrder`.
  4. `impose`, `imposed`, `sup_pow_le`, `of_both`.
  5. `BadDirected`, `directedUnion`, `exists_total`.
  6. `le_of_amortized`, `bracket`, `pow_reflect`, `slope`, `normalize`.
  7. `weak_separate`, `catalytic_comparison`, `iterates`.
  8. `Constraints`, `total_consistent`, `extend`.
  9. `extend_image`, `UpperJoin`, `extend_move`.
- **Clean order:**
  1. `lemmaA`.
  2. Price basics, `map_one` and `map_pow`.
  3. Distributivity algebra: `mul_sup_of`, `mul_le_mul_of`.
  4. `RelAxioms` basics, including `pow_cancel`, `asymp_cancel` and `all_le_of_degenerate`.
  5. `Tri`, `constStep/supStep/mulStep`, `Tri.psi/phi/phi'`.
  6. `Ext`, `Ext.relAxioms`, `Ext.dichotomy`.
  7. `exists_total_ext`.
  8. The `rate` functional: `rate_le, le_rate, bracket, rate_bracket, rate_mono, rate_mul, rate_sup, rate_unit, isPrice_rate, rel_of_rate_lt`.
  9. `real_ratio`.
  10. `theoremC`, `theoremE`, `theoremI`, and the unbundled forms.
- **Shared spine:** elementary facts, then one-step extension, then the dichotomy, then Zorn and totality, then a real-valued functional, then the main theorems. This is the scheme in Fritz AV I §6–7 and Strassen. NOTES:73 and the fetched Fritz text (Transcript, Prop 6.5 and Thm 6.6 summaries) state it. Class (ii).
- **Absent from Clean:**
  - `catalytic`, `CancelOrder`, `TotalOrder`, `impose`, `sup_pow_le`, `of_both`, `BadDirected`, `directedUnion`;
  - `slope`, `normalize`, `pow_reflect`;
  - `weak_separate`, `catalytic_comparison`;
  - compactness (`isClosed_price`, `isCompact_price`);
  - `prod`, `scale`, `weaken`, `UpperJoin`, `extend_move`.
- **Present only in Clean:** `Tri` and its identities, `Ext`, `asymp_cancel` with `hasymp`, `all_le_of_degenerate` and the `nd` field, `rate` defined as an infimum, `real_ratio`, and the unbundled wrappers.

### 3. Requested check (a): `impose` with factor placement `∃ n, S (p * b^n) (q * (a ⊔ b)^n)`. **Not used.**

- Grep of Clean for `impose`, `(a ⊔ b) ^`, `catalytic` and `BadDirected` finds no matches.
- Clean's extension relation is `Ext` (Clean:324-325). It is a sandwich through a join-polynomial witness with a free multiplier `w`. No power of `a ⊔ b` is built in.
- `Ext.relAxioms` proves transitivity with the multiplier `w * (t * w')` and the product polynomial `Tri.mul` (Clean:338-343). [OpenAI] `imposed` adds exponents `n + m` and needs a cancellative base (OAI:227-233).

### 4. Requested check (b): pairing `(x x', y x' ⊔ x y')`. **Used, in Theorem E only.**

- [OpenAI] `total_consistent` combines two bad pairs as `⟨x * a, y * a ⊔ x * b, …⟩` (OAI:496).
- Clean's `theoremE` does the same with `⟨s1 * s2, t1 * s2 ⊔ s1 * t2, …⟩` (Clean:779-783). The witnesses are `n = 1` and `w = s2` or `w = s1`. The factor placement is identical up to renaming.
- **Classification: (i) forced by the statement, with (ii) as background.** The combined pair must satisfy three constraints:
  - It must be `L`-bad. `L` is closed under products only (SPEC:41), so the lower element is naturally `s1·s2`.
  - It must be reachable from `s1 ≤ t1`, which gives `s1 s2 ≤ t1 s2`, and from `s2 ≤ t2`, which gives `s1 s2 ≤ s1 t2`.
  - Its upper element must be one element above both. SPEC:43 makes `U` closed under `⊔`, and SPEC:40 gives `L ⊆ U`, so `t1 s2 ⊔ s1 t2` is the minimal choice that has a `U`-bound.

  In [OpenAI], `Constraints.sup` (OAI:473) is used only at this step. So the SPEC hypothesis list effectively prescribes the trick. It is also the idempotent form of the classical "x ≤ y or a ≤ b ⇒ xa ≤ ya + xb" step. Weight as a contamination signal: **low**.
- Clean does **not** use the pairing in Theorem C, where [OpenAI] uses a singleton bad set (OAI:433-436). Clean's Theorem C combines `(x^N1, y^N1 u^K1)` and `(x^N2, y^N2 u^K2)` into `(x^(N1N2), y^(N1N2) u^max(K1N2, K2N1))` (Clean:681-695). [OpenAI] has no such construction.

### 5. Requested check (c): exponents `2m`, `k+1` and `2(k+1)`. **Not used.**

- [OpenAI] `iterates` (OAI:457-463):
  1. call `catalytic_comparison` at `m * 2`;
  2. instantiate `hk (k + 1)`;
  3. take the witness `j = 2 * (k + 1)`.
- Clean `theoremC` (Clean:660-728) argues by contrapositive:
  - `Bad = {(x^N, y^N u^K) : 0 < N, m K < N}` (Clean:665-666).
  - The bad pairs avoid `R` because `R(x^N, y^N u^K)` with `mK < N` gives the goal with `j = N` (Clean:667-676).
  - Asymptotic stability uses the exponent `m M + 1` (Clean:696-704).
  - Non-degeneracy of `u` in the maximal relation uses the bad pair `(x^(mk+1), y^(mk+1) u^k)` (Clean:707-714).
  - The final contradiction uses `y^(m+1) u ≲ x^(m+1)`, so `rate x ≥ rate y + 1/(m+1)` (Clean:720-728).
- Clean has no `2m`, no `k+1` amortization and no `2(k+1)` witness. Its `k + 1` occurrences are bracket widths and successor steps (Clean:160-175, 522, 544). Different.

### 6. Requested check (d): opening `by_cases hex : ∃ w d, L w d ∧ 0 < d`. **Not used verbatim. The same dichotomy appears in a different form.**

- [OpenAI] (OAI:514-518) splits on `by_cases hex : ∃ w d, L w d ∧ 0 < d`, then `swap`, and returns the zero price in the negative branch.
- Clean (Clean:765-770) splits on `by_cases hzero : ∀ x p, L x p → p = 0`. The positive branch returns the zero price. Otherwise `push Not` gives `p0 ≠ 0`, and `p0 > 0` follows from `hUnn`.
- Both prove `U`-bounds nonnegative by consistency against `L 1 0` and `R 1 y`. The terms are `h hC.one hx (hR.one_le _)` (OAI:516) and `hcons 1 y 0 q hL1 hy (hR.one_le y)` (Clean:744). This is the only short proof from SPEC's hypotheses.
- **Classification: (i) mathematically forced.** Any normalization route needs one positive prescribed value. If every prescribed value is 0, the zero price is the obvious witness. Quantifier, polarity and branch order differ. Weight: **low**.

### 7. Theorem E skeleton

- **[OpenAI]** (OAI:511-547):
  1. Extend to a total `S` via `total_consistent`.
  2. Prove `w` (the positive-value element) is a power unit for `S` (OAI:522-528).
  3. Normalize at `w` with `v w = d` through `normalize` and `scale` (OAI:530-532).
  4. Squeeze the `L` and `U` bounds with `bracket` and `le_of_amortized d` (OAI:534-547).
- **Clean** (Clean:733-850):
  1. Rerun `exists_total_ext` with `Bad = {(s,t) : L s p, U t q, q < p}` (Clean:771).
  2. Prove `hasymp` with `U u c` and the Archimedean property (Clean:788-795).
  3. Prove non-degeneracy of `u` from `p0 > 0` via `lemmaA` (Clean:803-811).
  4. Use `rate` normalized at **u**.
  5. Prove `p · rate y ≤ q · rate x` with the floor lemma `real_ratio` (Clean:619-651, 815-823).
  6. Rescale by `p0 / rate x0` (Clean:832).
- Different normalization point, different squeeze and a different real-number lemma. Normalizing at `u` and then rescaling resembles **Dual**, which REVIEW item 3 lists as "genuinely different" from OAI. Clean could not see Dual (item 13), so this is convergence on a natural route.

### 8. Theorem I skeleton: same, and forced by the statement

- [OpenAI] (OAI:556-574) sets `L x p := ∃ b, f b = x ∧ v b = p`, uses `Constraints L L`, and calls `extend` with `⟨u, rfl, rfl⟩`, so `c = v u`.
- Clean (Clean:855-874) sets `L z p := ∃ x, z = f x ∧ p = v x` with the equations oriented the other way, calls `theoremE … L L`, and takes `c = v u'` (Clean:870).
- **Classification: (i) and (ii).** SPEC Theorem I (SPEC:49) has no upper bounds, so `U := L` is the natural instance of E. `U u c` must come from the graph, so `c = v u'`. NOTES cites Fritz Remark 7.10 and Thm 7.17, and the fetched text (Transcript) confirms that Thm 7.17 is extension from a subsemiring containing `u`.

### 9. Small tricks and proof terms that coincide

| Clean | [OpenAI] | Class |
|---|---|---|
| `sup_both := hR.sup_le (hR.trans h1 (hR.of_le le_sup_left)) (hR.trans h2 (hR.of_le le_sup_right))` (Clean:142-144) | `sup` with the identical term (OAI:55-56) | (i) Canonical. It is essentially the only proof from (R1), (R2), (R4). |
| `mul_both := hR.trans (hR.mul_right c h1) (hR.mul_left b h2)` (Clean:133-135) | `mul`, identical (OAI:52-53) | (i) Canonical |
| `pow_le_pow` via `Nat.exists_eq_add_of_le`, `pow_add`, `le_mul` (Clean:149-152) | `pow_mono`, same three steps (OAI:66-69) | (i) Canonical |
| `asymp_cancel`: `⟨M, fun k => hR.trans (hR.le_mul _ z) (hR.trans (hR.pow_cancel h k) (hR.mul_left _ hM))⟩` (Clean:167-170) | `powers_of_catalytic`, the same three-link chain `le_mul_right → reuse → mul_left hk` (OAI:89-93) | (ii) This is the Fritz Thm 7.15 mechanism, "choose k with a ≤ u^k and 1 ≤ a u^k" and chain. The clean agent fetched it before writing (Transcript, result on "Removing the factor a in Theorem 7.15"). (R5) makes `1 ≤ z` free. This is the **highest proof-term similarity in the file**. It is explained by the literature and (R5). |
| `pow_cancel` (Clean:155-164) | `reuse` (OAI:80-87) | (ii) Same statement. The induction differs: Clean uses `mul_left (s^k) h` then `mul_right t ih`; [OpenAI] uses `mul_left _ ih` then `mul_left _ h`. |
| `bracket` returns `∃ k, R (u^k) (a^n) ∧ R (a^n) (u^(k+1))` (Clean:521-535) | `bracket` returns `∃ m, R (u^m) x ∧ R x (u^(m+1))` (OAI:352-361) | (ii) The name and shape are standard for Hölder-type cuts. The proofs differ: Clean uses `Nat.find` minimality, [OpenAI] uses induction on the exponent. Name coincidence: **low** weight. |
| `rate_mul` uses `lemmaA (c := 2)` with two brackets (Clean:561-585) | `normalize` uses `le_of_amortized (1 + 1)` with two brackets (OAI:405-417) | (ii) Slack 2 is forced: two brackets of width 1. SPEC listing Lemma A (SPEC:51) hints that an amortization lemma is available; see item 12. |
| `rate_sup` uses totality and `sup_le h refl` (Clean:587-597) | `normalize` sup case, the same (OAI:418-423) | (i) Forced by (P3) plus totality |
| `RelAxioms` field names `of_le, trans, mul_right, sup_le, one_le` | `Compatible`, the same names | SPEC fixes the order. The names are not in SPEC, but each is the Mathlib-idiomatic name for its statement (`sup_le`, `one_le`, `trans`, `of_le`, `mul_right`). The coincidence is plausible without contamination. Weight: **low to moderate**. This is the one shared feature that SPEC does not explain. |

### 10. Key differences of substance (Clean against [OpenAI])

1. **No cancellation anywhere.**
   - [OpenAI] makes the relation cancellative first (`catalytic_cancelOrder`, OAI:171-194). It works inside `CancelOrder` throughout and needs cancellation for `of_both` (OAI:263) and `pow_reflect` (OAI:368).
   - Clean keeps only (R1)–(R5). It carries the missing cancellation as an asymptotic condition `hasymp` on the bad set (Clean:412, 466-468).
2. **Dichotomy by Fritz's polynomial identity.**
   - [OpenAI] `of_both` expands `(a ⊔ b)^(n+m)` binomially (`sup_pow_le`, OAI:242-255) and cancels it.
   - Clean proves an idempotent version of Fritz Lemma 5.1, `P(c)Q(b) ⊔ Q(c)P(a) = P(c)Q(c)` (`Tri.phi`, Clean:295-305). It multiplies by `W·(P(c) ⊔ Q(c))` and outputs `∃ z, R (s z) (t z)` without cancelling (Clean:363-395).
3. **Rate as an upper-cut infimum, `inf {k/n : a^n ≲ u^k}`** (Clean:481-482). [OpenAI] uses a lower-cut supremum, `sSup {m/n : u^m ≲ x^n}` (OAI:376). Non-degeneracy is a structure field proved from the bad set (Clean:707-714, 803-811). [OpenAI] derives it from cancellation (`pow_reflect`).
4. **Theorem C by an infinite, asymptotically stable bad set** (item 5). [OpenAI] uses a singleton bad set plus the `2m` amortization.
5. **Theorem E normalized at u and rescaled with `real_ratio`** (item 7). [OpenAI] makes `w` the power unit.
6. **No compactness, no `extend_move`, no `UpperJoin`.** SPEC did not ask for them.

### 11. NOTES citations against what the proof does

I checked these against the Fritz AV I text the clean-room agent actually received: its ar5iv WebFetch results, preserved in the Transcript. I could not reopen the paper offline, so this checks consistency with the fetched paraphrases, not with the printed paper.

| NOTES step | Claim | Verdict |
|---|---|---|
| 3 (NOTES:84) | `asymp_cancel` follows the Thm 7.15 mechanism | **Accurate.** The fetched proof chains `x^{mj} ≤ a u^k x^{mj} ≤ … ≤ u^{2k+ℓj} y^{mj}`. Clean uses (R5) where Fritz uses `1 ≤ a u^k`. |
| 4 (NOTES:88-90) | `Tri.phi` adapts Lemma 5.1 | **Accurate as an adaptation.** With idempotent addition, `h_{i+1}(a,b) = (a⊔b)^i`. Clean proves the stronger identity with both sides equal to `P(c)Q(c)`, by its own structural induction. |
| 5 (NOTES:92-94) | `Ext` follows Lemma 6.3(a), with the multiplier `w` as Clean's own deviation | **Accurate.** The fetched 6.3(a) has witnesses `a ≤ Σ rᵢxⁱ`, `Σ rᵢyⁱ ≤ b` and transitivity by multiplying by `b⁻¹`. Clean's `w` replaces the division. |
| 6 (NOTES:96-98) | `Ext.dichotomy` follows Lemma 6.4 | **Accurate.** Fritz multiplies by `T`, applies 5.1 and cancels. Clean multiplies by `W(P(c)⊔Q(c))` and does not cancel. |
| 7 (NOTES:100-106) | Zorn and totality follow Thm 6.6 and Prop 6.5; the bad-set generalization is Clean's own | **Accurate.** The fetched Prop 6.5 avoids a single pair. |
| 8 (NOTES:108-110) | `rate` follows Thm 4.2 and Cor 4.3 (tropical case, Hölder) | **Accurate, loosely.** Fritz invokes Hölder's theorem on `F^×`. Clean builds the functional explicitly, and NOTES says so. |
| 9 (NOTES:112-114) | Theorem C is Thm 7.15 (a)⇒(b) with ε = 1/m | **Accurate at the statement level.** The proof route is not Fritz's, who goes through (f), Frac(S) and Thm 6.6. NOTES describes the bad-set argument, so a reader can see this, but the line "This is Fritz AV I Thm 7.15" should read "statement corresponds to". |
| 10 (NOTES:116-122) | Theorem E resembles Thm 7.17, and the proof is Clean's own | **Accurate and appropriately modest.** The fetched 7.17 proof uses compactness (Prop 7.9) and Lemma 7.14. |
| 11 (NOTES:124) | Theorem I compares to Remark 7.10 and Thm 7.17 | **Accurate.** |
| NOTES:72 | SPEC misattributes "A generalization of Strassen's theorem on preordered semirings" (Order 2022) to Fritz; it is by Vrana | **Credible.** The agent's search results include `arxiv.org/abs/2003.14176` and the Springer Order page. SPEC:55 should be corrected. |

---

## B. Leakage through SPEC.md

### 12. What SPEC contains beyond the bare statements

- **Statement material, all needed for the bridge's `type_of%` match:**
  - (D) (SPEC:15);
  - (R1)–(R5), in [OpenAI]'s field order (SPEC:18-22);
  - the power-unit body (SPEC:24);
  - (P1)–(P3), in [OpenAI]'s field order (SPEC:27-29);
  - Theorems C, E and I (SPEC:36-49). These include [OpenAI]'s Theorem C conclusion form `R (x^(m j)) (y^(m j) u^j)`, which is not Fritz's `⌊εn⌋` form, and [OpenAI]'s `Constraints` fields in [OpenAI]'s order (SPEC:39-45).
- **Lemma A (SPEC:51).** This is [OpenAI]'s helper `le_of_amortized`. SPEC needs it because the downstream chain uses `le_of_amortized` (REVIEW item 7), so it is legitimate interface. It does reveal that an amortization lemma suffices, and that is a **mild steer**. Clean uses it for `rate_mul` and in Theorem E (Clean:584-585, 808).
- **The literature parenthetical (SPEC:31).** It translates the setting into Fritz's language: monotone homomorphisms to the tropical reals, an idempotent semiring, "1 least". This steers toward the literature, not toward [OpenAI].
- **The literature list (SPEC:53-59)**, which contains one misattribution (item 11).
- **Packaging freedom (SPEC:34):** "explicit hypotheses or … your own structures".
- **Not in SPEC:**
  - no proof outline;
  - no auxiliary definitions (`catalytic`, `impose`, `CancelOrder`, `BadDirected`, `slope`, `normalize`, `Constraints`, `Consistent`);
  - no lemma names;
  - no mention of cancellation, Zorn, totality, normalization at `w`, the `2m` trick, or the zero-price case.

  The coordinator's task prompt to the clean-room agent (Transcript record 3) adds rules only, no mathematics.

### 13. Is it acceptable, and did it steer?

- **Acceptable as an interface specification.** The hypothesis shapes are [OpenAI]'s statements, and the bridge requires them. A clean-room process always fixes the interface.
- **Steering effects:**
  - The `U`-sup closure all but dictates the E pairing (item 4).
  - `U u c` dictates its Archimedean use in `hasymp` (Clean:788-795).
  - `L 1 0` together with (R5) dictates the nonnegativity and zero-price argument (item 6).
  - Lemma A hints at amortized bounds.

  These are statement-inherent, or near it for Lemma A. None transmits an [OpenAI] proof design: the defining choices of OAI (catalytic closure, `impose`, binomial cancellation, `BadDirected` over all compatible `S`, `slope`, normalizing at `w`, `2m`) are all absent from Clean.
- **Recommendation for future clean-room specs:** state Lemma A as "a bridge-only corollary, prove last", and correct the Vrana attribution.

---

## C. Correctness and independence of Clean and Bridge

### 14. Checks re-run on copies (no Lake, one file per job)

| Copy | Command | Result |
|---|---|---|
| `review\Review_CleanTropical.lean` (SHA-256 `B4B26D4F…66FCA`, identical to Clean and to `scratch\Verify_CleanTropical.lean`) | `Check-SharedLean.ps1 -Source <copy>`, no `-ProjectLib` | **Pass**, about 9 s, no errors or warnings. `lemmaA`, `theoremC`, `theoremE`, `theoremI` and the three `_unbundled` forms each depend on `[propext, Classical.choice, Quot.sound]` (`Review_CleanTropical.log`). |
| `review\Review_CleanRoomBridge.lean` (SHA-256 `BC89323F…C84EC`) | `-ProjectLib` with the 22 lines of `LadderLink.paths.txt` | **Pass**, about 9 s. `#check` output shows `oai_iterates`, `oai_extend`, `oai_extend_image` and `oai_le_of_amortized` with [OpenAI]'s statements; all four use the standard three axioms (`Review_CleanRoomBridge.log`). The output agrees with the original `CleanRoomBridge.log`. |

- I scanned Clean and Bridge for `sorry`, `admit`, `axiom`, `native_decide`, `implemented_by`, `set_option`, `unsafe` and `opaque`. There are no matches.
- Clean imports only Mathlib (Clean:1-8).
- Bridge lines 1-8 and 10-945 are **identical** to Clean lines 1-944 (exact string comparison). The Bridge adds only `import OAI…Tropical.Separation` (Bridge:9) and the bridge section (Bridge:947-999).

### 15. The bridge uses [OpenAI] statements only, never [OpenAI] proofs (machine-checked)

- `Review_BridgeDeps.lean` appends a metaprogram to the Bridge copy. It walks the transitive constant graph of each `oai_*` proof, including theorem bodies, through every `CleanRoom.*` and `OAI.*` constant, and lists every `OAI.*` constant it reaches together with its kind.
- **Result** (`Review_BridgeDeps.log`):
  - `oai_iterates`, `oai_extend` and `oai_extend_image` reach only [OpenAI] **structures and defs**: `Compatible`, `IsPrice`, `IsPowerUnit`, `SupDistrib`, `Constraints`, `Consistent`.
  - They also reach the constructor `IsPrice.mk` and **structure-field projections**: `Compatible.of_le/trans/mul_right/sup_le/one_le`, `SupDistrib.sup_mul`, `Constraints.one/upper/mul/mul_upper/sup`, `IsPrice.mono/mul/sup`. Lean reports these as theorems only because they are fields of Prop structures. They are hypothesis accessors, not proved lemmas.
  - **No [OpenAI] proved lemma is reached.** `iterates`, `extend`, `normalize`, `exists_total`, `of_both`, `le_of_amortized` and the rest do not appear.
  - `oai_le_of_amortized` reaches no [OpenAI] constant.
  - `CleanRoom.Tropical.theoremC` and `theoremE` reach no [OpenAI] constant.
  - Each bridge theorem reaches its matching clean theorem (`theoremC_unbundled`, `theoremE_unbundled` or `theoremI_unbundled`) and `lemmaA`.
- Bridge proof text (Bridge:957-988): only field repacking, then a call to the clean theorem.

### 16. Process evidence (the clean-room agent's own transcript)

- **Calls.** The 71 tool calls were: Read ×4, Grep ×8, Bash ×36, PowerShell ×5, WebSearch ×5, WebFetch ×8, Write ×2, Edit ×1, ToolSearch ×1, SubagentHandback ×1.
- **Local paths touched:**
  - SPEC;
  - the clean-room folder and its `scratch\`;
  - Mathlib sources under `L37\stable\.lake\packages\mathlib`;
  - the checker script, run as instructed;
  - one Read of the agent's own background-task output file, `AppData\Local\Temp\claude\…\tasks\bexm31gqc.output`. This file was the output of its `Test0` check. It is technically outside the two permitted locations, but it is benign.
- **Web:**
  - WebFetch went only to `arxiv.org` (2003.14176, 2112.05949, the 2003.13835 PDF) and `ar5iv.labs.arxiv.org` (2003.13835 and 2003.14176).
  - Search results were arxiv.org, one Springer page and one personal page of Zuiddam's. **No GitHub URL appeared.**
- **Term search.** The transcript has zero hits for `BadDirected`, `impose`, `Separation.lean`, `TropicalDuality`, `OAI.`, `grid31`, `powers_of_catalytic` and `le_of_amortized`.
  - `OpenAI` and `CHECKPOINTS` appear only in the rule text of the prompt and SPEC.
  - `catalytic` appears once, in an arXiv search-result title ("Asymptotic and catalytic containment…").
- **Header correction.** The first draft header cited Strassen and Zuiddam as consulted. It was corrected to "not consulted directly" before the final run (Transcript; NOTES:73). This is an honest correction.
- **Residual caveat.** Process isolation covers files and web pages. It does not cover what the model may have seen in training. The textual evidence (items 1-10: different architecture, 6 of 589 lines verbatim, all generic) shows no sign of a recalled [OpenAI] proof. I make no stronger claim.

### 17. Maintenance note

Bridge contains a full copy of Clean rather than importing it, the same pattern as REVIEW's maintenance note. The two are identical today (item 14). Make `CleanTropical` a module and import it, or add a hash check, so that they cannot drift.

---

## D. Verdict

### 18. Clean-room, with the interface fixed by [OpenAI]'s statements

| Feature shared with [OpenAI] | Cause |
|---|---|
| Five relation axioms, power unit, price | SPEC statements (i) |
| Five-field names of `RelAxioms` | Mathlib idiom; SPEC fixes the order |
| Overall Zorn, totality and real-functional scheme | Fritz and Strassen (ii) |
| `asymp_cancel` chain | Fritz Thm 7.15 mechanism (ii) |
| E pairing `(s1s2, t1s2 ⊔ s1t2)` | Forced by the U-closure hypotheses (i) |
| Zero-price case | Forced (i) |
| I via E with L = U | Forced (i) |
| `bracket` name, slack 2 | Standard (ii) |

None of [OpenAI]'s distinctive design choices appears: catalytic closure, `CancelOrder`, the `impose` encoding, binomial cancellation, `BadDirected` over all compatible relations, `slope` and `normalize`, the `2m`, `k+1`, `2(k+1)` amortization, or normalizing at `w`. Compare REVIEW item 3, where Dual shares 14 declaration names and every one of these tricks.

**Paragraph for the project documentation:**

> `CleanTropical.lean` (namespace `CleanRoom.Tropical`) is a clean-room Lean proof of the tropical comparison theorem (C), the constrained price-extension theorem (E), extension along a join-preserving monoid map (I), and the amortization lemma (A). The statements are an interface taken from **[OpenAI]** `Tensor/Tropical/Separation.lean` (`Compatible.iterates`, `Compatible.extend`, `Compatible.extend_image`, `le_of_amortized`). They were given to a fresh agent in `SPEC.md` as statements and literature only. The agent's session record shows that it read only that specification, Mathlib sources and arXiv, and never opened OpenAI's file or the earlier adapted re-proof. The proof follows T. Fritz, *Abstract Vergleichsstellensätze for preordered semifields and semirings I* (arXiv:2003.13835):
> - an idempotent form of the polynomial identity (Lemma 5.1);
> - one-step extensions with a multiplier in place of division (Lemmas 6.3–6.4);
> - Zorn's lemma and totality (Prop. 6.5, Thm. 6.6), generalized to an asymptotically stable set of forbidden pairs;
> - an explicit rate functional in place of Hölder's embedding (Thm. 4.2).
>
> It does not use OpenAI's catalytic or cancellative closure, `impose` encoding, binomial cancellation or amortization exponents. The features it shares with OpenAI's proof are either forced by the shared statements, for example combining two violated constraints as (s₁s₂, t₁s₂ ⊔ s₁t₂), or standard in the literature. `CleanRoomBridge.lean` derives OpenAI's four statements, stated as `type_of%` of the OpenAI declarations, from these theorems alone. A dependency audit confirms that the bridge reaches OpenAI's definitions and structure fields but no OpenAI proof. All results depend only on `propext`, `Classical.choice` and `Quot.sound`.
