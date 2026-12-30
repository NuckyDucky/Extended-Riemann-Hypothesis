# How far the cylinder constructions reach on the fixed-scale ladder

Claude, 23 December 2026, revision 2 (same day). Private working directory. Nothing was sent, pushed or published, and nothing in `ERH-Local` was modified.

Labels:
- **VERIFIED**: checked in Lean here, or read at the cited file and line.
- **WRITTEN**: a proof written here but not formalized.
- **INFERRED**: an argument from statements that were read, not yet written out in full.
- **PROPOSED**: a route that has not been carried out.

Baseline: `NuckyDucky/Extended-Riemann-Hypothesis` at `d78f54c9`, and the local Green Grid translation in `ERH-Local/work/lean-night/quaternion/forward`. This builds on `ERH-Local/work/claude-sextic-20261223` (files 04 to 07).

Revision 2 does five things.
1. It formalizes Theorem R.
2. It connects Theorem R to the project's own contour-shift theorem, `GreenGrid.mass_bound`.
3. It re-evaluates every construction against the exact input Theorem R needs.
4. It answers the external review point by point (§7).
5. It narrows the claims of revision 1 that went further than what is proved.

## Result

For a Galois field K, the fixed-J margin guard sits between two zero-free strips.

| Link | Statement | Status |
|---|---|---|
| ZF ⇒ class bound, identity class and ℚ | ζ_K ≠ 0 on Re s > β ⇒ θ_1(x) = x/d + O(x^t), every t > β | VERIFIED: `classBound_one` with the project's `GreenGrid.mass_bound` and `FieldPolynomial.growth` |
| ZF ⇒ class bound, g ≠ 1 | the same for every Frobenius class | WRITTEN (classical: Deuring + explicit formula), not formalized |
| class bounds ⇒ guard (Theorem R) | ClassBound K g⁻¹ β for each tested g, with β < reverseCut J = 1/2 + 25/(J+49) ⇒ `MarginGuard K J use` | VERIFIED: `LadderReverse.margin_of_class_bounds` |
| class bounds ⇒ Route B input (25 Dec) | ∀ε>0, ∀g ∈ G′∖{1}: ClassBound K g⁻¹ (1/2+ε) ⇒ `NoDerivedExcess K` (verbatim copy of `CommutatorComparison.NoDerivedExcess`), with q = 2. Uses that `fails_late` is eventual in s.b and `Scale.large = comap b atTop`; identity class not needed | VERIFIED: `LadderReverse.noDerivedExcess_of_classBounds` (`LadderRouteB.lean`; trace `LadderRouteBTrace.lean` → `LadderRouteB-names.txt`: 169 project constants, OAI modules only Primes.{Band,Dirichlet,Excess,Frob,Scale} and Place definitions, 0 forbidden names, Mathlib `RiemannHypothesis` not reached) |
| guard pair ⇒ ZF | `MarginGuard ℚ J (·=1)` ∧ `MarginGuard K J (·≠1)` ⇒ ζ_K ≠ 0 on Re s > cutoff J = 1/2 + 51/(2J+100) | VERIFIED: `LadderLink.margin_clear` |

At J = 100000 the two thresholds are 0.500249878 and 0.500254873. The gap is under 1/(2J) (`gap`, VERIFIED).

Two compositions are now proved end to end in Lean.
- `rational_guard_of_zero_free`: a zero-free half-plane Re s > β for the pole-removed Riemann zeta continuation, with 1/2 ≤ β < reverseCut J, gives `MarginGuard ℚ J (·=1)`. That is the whole rational half of the pair `margin_clear` uses.
- `split_guard_of_zero_free`: the same for K, at the identity class.

Every axiom report is `propext, Classical.choice, Quot.sound`. The declaration walk reaches no forbidden name and no RH or ERH conclusion (§4).

What is still missing for the nonidentity half is a Chebotarev bound with an error term for each class g ≠ 1. Section 6 gives two routes:
- Deuring plus Hecke L-functions, built from the ground up;
- a mean-over-g guard, which needs only what the project already has.

Consequences:

1. **J ≥ 100000 is a restriction of the current framework.** OpenAI's `ScaleParams` has the field `J_large : 100000 ≤ J`. Below 100000, every guard and `Pair` hold vacuously (`guards_vacuous`, `pair_vacuous`, VERIFIED). So the rows J = 100, 1000 and 10000 in the account's §9 table are values of the formula, not rungs of this framework. The cylinder mathematics itself does not need this bound. A framework with a smaller minimum J would need `GreenGrid.clear`, which assumes `hJ : 100000 ≤ J`, re-proved for the new range.
2. **The base q and the successful powers are flexible, and Theorem R keeps that.** `MarginGuard` chooses q (and α) separately for each P. The rational guard and the nonidentity guard are two separate statements, so they may use different bases and different sets of powers. In the other direction, `along_of_class_bounds` gives the guard for every base q ≥ 2 and every margin α > 0, at every late power, not just infinitely many. So whatever q the forward side wants is available.
3. **Every rung is a zero-free strip of fixed width.** `cutoff J < 1 ↔ 2 ≤ J` (`strip_iff`, VERIFIED). No such strip is known for any Dedekind zeta function, ζ included. Revision 1 went from this to "none of the constructions reaches a rung" and treated the constructions as unable to contribute. The accurate statement is narrower: **no construction currently proves a rung.** Several of them supply part of the input Theorem R needs, or reduce it (§3).
4. **Neither direction uses OpenAI's tensor machinery** (§4). Both rely on OpenAI's formalized definitions and classical analysis: places, bands, scales and the Dedekind continuation. Neither relies on its argument for ERH.

## 1. Corrections to the account

| Account says | Source shows | Status |
|---|---|---|
| §9 table: J = 100, 1000, 10000 give boundaries 0.67, 0.524, 0.5025 | `ScaleParams.J_large : 100000 ≤ J`. Below 100000 every guard is vacuous in this framework and `clear` does not apply | VERIFIED |
| §6: "a quantitative ladder of intermediate objectives" | The first rung is already a zero-free strip at 0.500255 | VERIFIED (`first_rung`) |
| §7: "one successful admissible dilation at each of arbitrarily late successful scales" | `Along q P` needs more. For infinitely many k, **every** scale record at b = qᵏ must have some t ∈ H, and so must every tested direction. Every record means any L, core and H allowed by `RegularL` and `RegularH`. q and α are chosen per P = (J, c) before k | VERIFIED |
| §8: forcing theorems find "conditions under which favorable configurations must occur" | Every forcing theorem found runs from an off-line zero, or a failed criterion, to excess on every late window. Forcing is still essential to the forward implication (§3) | VERIFIED |
| §9: "The reverse implication still requires verification" | Theorem R is now in Lean with Chebotarev-with-error as an explicit premise. The premise is proved from a zero-free half-plane for the identity class and for ℚ | VERIFIED; g ≠ 1 WRITTEN |
| §§1–3 identities | Fixed pair p log p + q log q = 0, μ = −L²pq, L = ±i·exp(−sin d) ≈ ±0.5098636055i with μ = 1, R³ = (iR)³ = 1, efg = 1 | Recomputed |

## 2. Theorem R in Lean

File: `LadderReverse.lean` (namespace `LadderReverse`).

**Premise.** `ClassBound K g β` means |θ_g(x) − x/d| ≤ C·x^β·log²x for x ≥ x₀, where θ_g(x) = Σ_{p≤x} mass(g, p)·log p. Here `mass` is OpenAI's place mass, so θ_g is the Chebotarev function of the class of g divided by its size.

**Conclusion.** `margin_of_class_bounds (hβ : β < reverseCut J) (h : ∀ g, use g → ClassBound K g⁻¹ β) : MarginGuard K J use`.

The proof has three steps.

1. **Averaging (`average_le`).** Fix one interval [a₁, a₂] of H in log coordinates.
   - The integral over u ∈ [a₁, a₂] of the dilated band weight equals an integral, over the log image of the core, of single window sums. Each window is X·e^(v−a₂) < p ≤ X·e^(v−a₁) (Fubini, translation invariance).
   - The core's log image has measure at most log q, because core ⊆ L and L is fundamental.
   - If the guard failed everywhere on the interval, then ℓ·(base + α·edge) ≤ log q·U, where U bounds every window.
   - This replaces the Lipschitz-kernel argument of revision 1.
2. **Abel summation (`window_le`).** The premise bounds each window, (A, A·e^ℓ] with A ≥ X/b² and A·e^ℓ ≤ X·b², by ℓ/d + 1/(dA) + C·A^(β−1)·log²B·(2+ℓ). Only the upper half of the premise is used.
3. **Exponents (`exponent_step`).** If β < reverseCut J, the error terms are eventually below P.c·α·b/m. The proof uses `reverse_exponent`: (2J+100)(β−1) + 2(1−β) < 1 − J exactly when β < reverseCut J.

**Uniformity (review point 4).** The constants depend only on K, the premise's C and x₀, β, J, c, q and α. The proof never uses the following:
- which core is chosen, or how many intervals it has (up to m¹⁰⁰);
- which interval of H is used;
- where the dilation lies inside it;
- any property of the record P beyond J and c.

Every tested g gets its own threshold, and `Filter.eventually_all` combines the finitely many g. So the bound holds uniformly over everything the guard quantifies over. The Lipschitz property of revision 1's kernel is no longer needed.

**Connection to the project's analytic work.**
- `split_prefix_eq`: at the identity, d·θ_1 is exactly the project's `SplitPrefix.mass`. This uses OpenAI's `mass_one` (identity mass = splitting indicator, at every prime) and the project's `RelativeSelector.splits_iff`.
- `classBound_one`: the prefix bound |mass K m − m| ≤ C·m^t of `GreenGrid.mass_bound` gives `ClassBound K 1 t`.
- `split_guard_of_zero_free`, `rational_guard_of_zero_free`: combine these with `FieldPolynomial.growth`, then apply Theorem R with t = (β + reverseCut J)/2.

These are the project's own contour shift (`GreenGridContour`, `GreenGridStrip`) and growth bound (`FieldPolynomial`), which were built earlier for `GreenGridDecay` and never linked to the ladder.

**Endpoint loss.** Dilations and the core each range over [1/b, b], so primes as small as X/b² enter. That costs the factor b^(2(1−β)) and produces the gap cutoff J − reverseCut J < 1/(2J). At J = 100000 the gap is 4.995 × 10⁻⁶.

## 3. What each construction contributes

The yardstick is the input Theorem R consumes: an upper bound Σ_window w ≤ ℓ/d + o(b^(1−J)) for the window family in §2. Only the average over v in the log core is needed. In √x-normalization this is a one-sided bound E(u) ≪ e^(η_J·u) with a fixed η_J ≈ 25/(J+49) (INFERRED).

Several project criteria are stated "for every η > 0", which is RH strength. Their proofs often work for one η at a time, and the fixed-η form is then exactly one rung.

Details, line references and verdicts are in `survey/theory-support.md` (written by a research agent; the items marked VERIFIED below were re-read here).

| Construction | Exact statement | What it supplies toward the yardstick | Proves a rung now? |
|---|---|---|---|
| `GreenGrid.mass_bound` | `GreenGridStrip.lean:140`: a strip at β gives \|d·θ_split(m) − m\| ≤ C·mᵗ for every t > β | The identity class and ℚ, completely, given the strip. Now wired into Theorem R (VERIFIED here). For S₃ fields such as W, the class indicators are combinations of normal-subgroup indicators, so W, ℚ(√−23) and ℚ give every class (INFERRED) | No: the strip is its input |
| PrimeCofactors (6) | `PrimeCofactors.md:118–124`: ‖√X Σ_{p≤L}…‖_{L²(m,m+1)} ≪ N^(−1/8) + √N(L/N)^(3/2); "L = N^{2/3} costs O(1)" (written proof, VERIFIED) | Removes every first-power prime up to N^(2/3) at bounded cost, which is the easy part of the remainder | No |
| PrimeCofactors (2) ⇔ (G) | (2) at `PrimeCofactors.md:27–32`: ∫_m^{m+1}(−B)₊ ≪_η e^(ηm), "remains open". (G) at `SingleWidth.md:9–12`: ∫_X^{X+1} E_b(u)₊ ≪_η e^(ηX), "open arithmetic hypothesis". Equivalence at `PrimeCofactors.md:176–185` (VERIFIED) | The proof of (2) ⇒ (G) works at each fixed η ∈ (0, 1/2) (`:185`, VERIFIED). So (G) at η_J is a rung-strength statement for the identity class of W, not RH strength. The open piece is a one-sided bilinear bound for p > X^(2/3), k < X^(1/3) | No: (2) at η_J is open |
| PrimeCofactors (3) | `PrimeCofactors.md:38–43`: the averaged sign is favorable; "It does not bound the negative part in (2)" (VERIFIED) | Fixes the mean | No |
| ζ_W has no real zero | `Arithmetic.md:76` (written proof, VERIFIED) | Removes the sign obstruction, so a one-sided bound of either sign gives the strip for W | No |
| Integrated deficit | `GreenGridDirect.md:74–81`. Failure forces log q·∫(B_h − h/d)₊ ≥ c(c−h)h·log m·e, where B_h is a yardstick window | Its contrapositive is a weaker, L¹-averaged sufficient test: positive part only, averaged over positions, budget κ·e rather than o(e). It lets mean-square tools act | No |
| TailBudget / BoundedTail(r) | `GreenGridTail.lean`, `RouteA.lean:100–103` | A rung-level equivalent that uses split primes only, one-sided, with a bounded budget, required only cofinally (INFERRED) | No |
| Excursions | `SexticCountExcursions.lean:120–124, 143–148, 169–172` | Exact, but they see only χ_std. Nothing in the project bounds the rise or drop better than the trivial or prime ideal theorem bound, ε = 1/2 − o(1) | No |
| Joins | `GreenBlockVolume.lean:104–109`: CofinalLongAndJoin ↔ CofinalSexticVolumes | An equivalence. It localizes the difficulty in the sign coherence of the block nets | No |
| Prime-pair overlap | `split_rows`, `charge`, `negligible`, `wide` | **Essential to the forward translation.** It caps the close-pair term D_R(t) by εe²/2, so a failed margin forces many survivors. The caps are integer counts, the main term (W_g − A)² is untouched, and `wide` shows the guard cannot see pairs closer than about √X/b³ | Forward only |
| Forcing | `vanish`, `AxisMean.select`, `GreenMix.forced` | **Essential to the forward implication.** It turns cofinal criteria into eventual ones. `vanish` and `select` act on the mean weight over a family of directions, which is the basis of the mean-guard route (§6) | Forward only |
| Baire widths | `fixed_width_of_local` (`BaireWidths.lean:13–18`) | Chooses one window width from stable, dense good widths. For the margin α the good sets at one power are nested up-sets, so a uniform α < 1 exists exactly when liminf α*ₖ < 1. Scope: this is about choosing α, not about the width criteria | No |
| Short-interval results | `short-intervals/README.md:7, 111–114, 184` | Logarithmic savings only | No |

**Finite evidence (corrected).** Revision 1 argued from x^0.000255 ≤ 1.0055 at x = 2³¹ that the excursion maxima "cannot bear on any rung". That number is a per-term growth factor, not a bound on any statistic, as the review says. Two points replace it.
- A zero that violates a rung must lie above the verified height, and no finite computation fixes an asymptotic exponent.
- The project's data do not show monotone decrease. The shell at m = 13,360,686,397 gives (S_m)₊²/D_m between 1.720203 and 1.720204, above the earlier 1.271 (`Proofs/library/bd7c4145…md:247`, VERIFIED). That statistic is (S_m)₊²/D_m, not an excursion maximum.

Separately, 1/κ_J = 200100/51 ≈ 3923.5 is the source of the bound r ≤ 3923 in the pricing results. The pricing argument in `GreenGridPowers.md` is untouched by any of this.

## 4. Dependency walks

**Forward rung** (`LadderTrace.lean`, from revision 1).
- 90,302 constants are reached; 2,127 of them lie outside Lean and Mathlib.
- 1,804 of those are owned by 77 OpenAI modules: places, adeles, Hecke characters, Tate's thesis and contour integrals.
- The forbidden list has 0 hits. The full list is in `LadderTrace-names.txt`.

**Reverse direction** (`LadderReverseTrace.lean`). This is `LadderReverse.lean` plus a walk over types, values and constructors.

| Root | Constants | Outside Mathlib/core | Modules (OpenAI / other) | Forbidden hits | Mathlib `RiemannHypothesis` reached |
|---|---|---|---|---|---|
| `margin_of_class_bounds` | 60,223 | 170 | 7 / 8 | 0 | no |
| `split_guard_of_zero_free` | 88,946 | 1,161 | 13 / 82 | 0 | no |
| `rational_guard_of_zero_free` | 88,959 | 1,164 | 13 / 83 | 0 | no |

- **OpenAI modules reached by Theorem R:**
  - `Primes.Band`, `Dirichlet`, `Frob` and `Scale`;
  - three `Transcendence.Arith.Place` modules.
- **Added by the split bridge:**
  - `DedekindZeta`, `Primes.FrobAPI`;
  - `Arith.Adelic.Defs`, `Arith.Artin.AnalyticDedekind`;
  - `Place.Padic`, `Place.Product`.
- **Other modules reached by the split bridge:** the project's analytic chain. That is `GreenGridContour`, `GreenGridStrip`, `SplitPrefix`, `SplitCorrection`, `FieldPolynomial`, `FieldGrowth`, `ThetaEdges`, `ThetaStrip`, `GammaEdges`, `VerticalTransfer`, `RationalShortPerron`, `MellinContourShift` and the `Dedekind*` modules. It also includes 48 modules (49 for the rational root) of the vendored `DedekindZetaZeroFree` package (mixed theta, Mellin, Poisson, ideal-norm series), which should be credited to its authors in anything that uses this bridge.
- **Forbidden list.** It is the list of `route-a-audit/replay_translation.py`. Matching skips the substring "RiemannHypothesis" inside the namespace name `ExtendedRiemannHypothesis`; revision 1 applied the same exclusion by hand.
- **Name lists.** `LadderReverse-names.txt` lists each reached constant outside Mathlib with its module.

As in revision 1, both directions rely on OpenAI's formalization of classical objects, not on its argument for ERH. Whether that counts as independent under your standard is your call.

## 5. Files and how to recheck

| File | Content | Result |
|---|---|---|
| `LadderArithmetic.lean` | `no_small_exponent`, `vacuous`, `first_rung`, `first_rung_reverse`, `forward_exponent`, `reverse_exponent`, `gap_eq`, `gap`, `strip_iff` | 9 axiom reports, all standard (`LadderArithmetic.log`) |
| `LadderLink.lean` | `guards_vacuous`, `pair_vacuous`, `margin_clear` | 3 axiom reports, all standard (`LadderLink.log`) |
| `LadderTrace.lean` | Walk of the forward rung | `LadderTrace.log`, `LadderTrace-names.txt` |
| `LadderReverse.lean` | Theorem R and the split bridge: `window_le`, `average_le`, `exponent_step`, `window_sum_eq`, `fails_late`, `eventually_fails`, `along_of_class_bounds`, `margin_of_class_bounds`, `split_prefix_eq`, `classBound_one`, `split_guard_of_zero_free`, `rational_guard_of_zero_free` | 9 axiom reports, all `propext, Classical.choice, Quot.sound` (`LadderReverse.log`) |
| `LadderReverseTrace.lean` | `LadderReverse.lean` plus the walk of §4 | `LadderReverseTrace.log`, `LadderReverse-names.txt` |
| `LadderLink.paths.txt`, `LadderReverse.paths.txt` | Library roots. The second adds `joint-project20/lib`, `GreenGridStrip`, `GreenGridContour` and seven local libraries (split prefix, field polynomial and growth, theta and gamma edges, split correction, theta strip) | |
| `survey/theory-support.md` | Each construction against the yardstick, with exact statements, classes and what to build | Research agent; spot-checked here |
| `survey/formal-support.md`, `survey/SplitFromZeroFree.lean` | The formal machinery found, and the first composition of `mass_bound` with `FieldPolynomial.growth` | Research agent; the bridge log shows standard axioms |

All checks used the shared wrapper: Lean 4.37.0, commit 8ace68f1, Mathlib b19a33db. Each was one queued job, with no Lake and no rebuilds.

```powershell
$E = '~\ERH-Local'; $W = '~\ERH-Link\margin-ladder-20261223'
& "$E\L37\Check-SharedLean.ps1" -Source "$W\LadderArithmetic.lean" -ProjectLib @("$E\L37\day19\unified20\lib")
& "$E\L37\Check-SharedLean.ps1" -Source "$W\LadderLink.lean" -ProjectLib (Get-Content "$W\LadderLink.paths.txt")
& "$E\L37\Check-SharedLean.ps1" -Source "$W\LadderReverse.lean" -ProjectLib (Get-Content "$W\LadderReverse.paths.txt")
```

`LadderReverseTrace.lean` runs with the third command and writes `LadderReverse-names.txt` here. `LadderReverse.lean` raises `maxRecDepth` for `exponent_step` and `fails_late`; the root cause of the default-limit failure was not identified. It also emits deprecation warnings for `dif_pos`, `if_pos` and similar; they do not affect the result. Hashes are in `SHA256SUMS`.

## 6. Not done, and the two routes to the nonidentity half

**Route A, mean guard (PROPOSED; recommended).**
- `vanish` and `AxisMean.select` already act on the mean weight over a family of directions, and `vanish` uses `G := Unit` for the ℚ step (read by the survey agent, not re-checked here). This suggests stating the K-guard for w̄ = Σ_{g≠1} primeWeight(g)/(d−1), the mean over the nonidentity elements.
- For unramified p, Σ_g mass(g, p) = 1. So Σ_{g≠1} θ_g = θ_ℚ − θ_1, up to finitely many ramified primes, and both terms are already covered by `mass_bound`.
- The steps to build:
  1. a guard for an arbitrary weight, and the forward chain with the mean weight (`rows_of_margin`, `row_guard`, `clear`);
  2. Σ_g mass = 1 at unramified primes;
  3. the reverse direction for the mean weight, which reuses `average_le` and `window_le` unchanged.
- This would make both directions project-owned for every Galois K. The trade-off is that it restates the K-guard, which is your decision.

**Route B, per-class Chebotarev (WRITTEN; weeks of ground-up work).**
- Deuring's reduction to Hecke L-functions of K/K^⟨g⟩.
- Polynomial growth of those L-functions in strips. Nothing in the workspace provides it.
- Matching Hecke character values to `Frob.mass`.
- The contour shift over a base field other than ℚ.
- The vendored `DedekindZetaZeroFree` factorization covers only the factorization step.

**Other open items.**
- PrimeCofactors at fixed η: restate (2) ⇔ (G) at fixed η, and formalize the one-sided Landau bridge (G)_η ⇒ ζ_W ≠ 0 on Re s > 1/2 + η, using `Arithmetic.md:76`. Then (G)_{η_J} feeds Theorem R for W. The bilinear bound on B for p > X^(2/3) is the one genuinely new estimate, and nothing in the project yet beats the trivial exponent there.
- No separate kernel replay. The new files were elaborated over existing compiled objects, which Lean trusts on import.
- Account claims not checked: the Spire constant 12.025, the fifteen pitch predictions, and the 36,486-declaration replay counts. 07 checked the last of these against the receipts.

## 7. Response to the external review

| Point | Response |
|---|---|
| 1. J ≥ 100000 is a framework restriction | Agreed; restated in Result 1 |
| 2. Quantifier flexibility | Agreed and kept. `MarginGuard` picks q per P, the two guards are separate statements, and Theorem R gives every q ≥ 2 and α > 0 at every late power (Result 2) |
| 3. Forward implication | Unchanged. The dependency counts are in §4 and `LadderTrace-names.txt` |
| 4. Theorem R needs uniformity, beyond the Lipschitz property | Addressed. The Lean proof uses single-window bounds and Fubini over the core, and is uniform over every quantified object (§2). The premise is explicit; for g = 1 and ℚ it is proved from a zero-free half-plane |
| 5. "Cannot contribute" is too broad | Agreed. Replaced by "no construction currently proves a rung", with what each one contributes (§3) |
| 6. PrimeCofactors (2), (6), (G) | Quoted with lines in §3. The equivalence holds at fixed η, so the earlier "RH strength" applied only to the all-η form |
| 7. Excursions | Kept, scoped to χ_std; "ε = 1/2 − o(1)" replaces "exponent 1/2 − o(1)" |
| 8. Joins | Kept as an equivalence that localizes the difficulty |
| 9. Pair overlap is essential | Agreed; stated as essential to the forward translation (§3) |
| 10. Baire needs more evidence | Scoped to the choice of α, with the nested up-set argument (§3) |
| 11. Forcing is essential | Agreed; it also supplies the mean structure behind Route A |
| 12. The 0.55% figure is overstated | Agreed; replaced (§3, Finite evidence) |
| 13. Pricing remains intact | Agreed |
