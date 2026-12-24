# What the project's own constructions contribute to the window bound

Claude, 23 December 2026. Private working file. Read-only survey of `ERH-Local` (nothing there was changed) and of `ERH-Local/tmp/xi-git` at `d78f54c9` (read with `git show`). No Lean was run.

Labels. **VERIFIED**: I read the statement in the source at the cited file and line. **INFERRED**: my own argument from the statements; it has not been formalized or checked by anyone else. Status labels in quotes are the source's own.

## 0. The yardstick, and how to read the ladder

Theorem R needs one input (README §2, Step 2). For every window (A, A·e^ℓ] with A ∈ [X/b², X·b²] and c ≤ ℓ ≤ 2 log b, uniformly over windows:

  Σ_{p in window} primeWeight(g⁻¹, p) ≤ ℓ/d + o(e),  e = b^(1−J).

Only an upper bound is needed, and only its average against the kernel φ over v ∈ log(core). In θ-normalization, a relative error of b^(1−J) at A ≈ X = b^(2J+100) is an absolute error A^β with β = 1/2 + 25/(J+49) at the bottom endpoint A = X/b², and β = 1/2 + 51/(2J+100) at the centre. **In √x-normalization the yardstick is therefore a one-sided bound E(u) ≪ e^{η_J u} with fixed η_J ≈ 25/(J+49)** (INFERRED, arithmetic). Every construction below is compared with that form. This matters: several of the project's criteria are stated "for every η > 0" (RH strength), but the proofs often work η by η, and then a fixed-η version is exactly one rung.

## 1. PrimeCofactors (2), (6), (G), (3)

Source: `secondary-research/supplements/liu/short-intervals/list-boundary/PrimeCofactors.md` and `SingleWidth.md`. Field: W, the splitting field of x³ − x − 1, group S₃, d = 6. E(u) is the √p-normalized tent sum over primes represented by x² + xy + 6y², which are exactly the primes that **split completely** in W. Its weight 6 = |G|/|C| for C = {1}.

**Exact statements (VERIFIED).**
- (G), `SingleWidth.md:9–12`, labelled "**open arithmetic hypothesis**": ∫_X^{X+1} E_b(u)₊ du ≪_η e^{ηX}, for every η > 0.
- (2), `PrimeCofactors.md:27–32`, "The condition remains **open**": ∫_m^{m+1} (−B(u))₊ du ≪_η e^{ηm}.
- (6), `PrimeCofactors.md:118–124`, a written proof (unconditional): ‖√X Σ_{p≤L} (Λ_P(p)/p)·S_P(X/p)‖_{L²(m,m+1)} ≪ N^{−1/8} + √N·(L/N)^{3/2}; "L = N^{2/3} costs O(1)".
- (3), `PrimeCofactors.md:38–43`, proved: (K∗B)(u) → J₀(2 − D_A(1/2) − D_C(1/2)) > J₀ > 0. "favorable sign **after averaging**. It does not bound the negative part in (2)."
- The equivalence (2) ⇔ (G) is proved at `PrimeCofactors.md:176–185`.

**What the equivalence proof shows (INFERRED from reading it).** Both directions work at each fixed η ∈ (0, 1/2):
- (2) ⇒ (G) needs only Σ (k+1)q^k e^{ηkb} < ∞ with q = e^{−b/2}, line 185.
- (G) ⇒ (2) uses the unit-cell L¹ bound (3) of SingleWidth at the same η.

So (2)_η ⇔ (G)_η for each η. The "RH strength" in the earlier report belongs to the all-η form. The fixed-η form (G)_{η_J} is a one-sided, unit-averaged, tent-smoothed bound on a Frobenius class sum (the identity class of W) at exactly rung strength.

**Gap.** B is a bilinear sum: B = Σ_{2≤k≪X^{1/3}} r₀(k)/k · [√X Σ_{p > L_m} (log p/p)·J(log(pk/X))].
- Each bracket is a split- or 3-cycle-class prime sum at scale X/k ≥ X^{2/3}. Its kernel J is the second difference of the tent, with zero mass and zero first moment.
- The trivial bound is B ≪ √X log X, which is η = 1/2. The prime ideal theorem saves only powers of log.
- (6) removes every first-power prime up to N^{2/3} at O(1) cost, which is enough for (2) at any η ≥ 0.
- The rung needs η_J ≈ 25/J. That requires cancellation in the large-prime, small-cofactor range p > X^{2/3}/(1+m), k < X^{1/3}. In that range the Poisson step behind (6) has no room, since Y = X/p is small.

**Mapping to the yardstick.**
- Kind of bound: an upper bound on an averaged, smoothed window sum. The positive part of E is the excess of split primes, integrated over one unit of log centre.
- Scale: windows of log-length about b = 1/10 around e^u. The yardstick's windows have log-length ℓ ≥ c with ℓ ≤ 2 log b, and both kinds are fixed-ratio windows.
- Weights: Frobenius-weighted, for the identity class of W. This is the field-K side, not ℚ.
- Smoothing: the tent H_b and the yardstick kernel φ (README Step 2, 1-Lipschitz, ∫φ = ℓλ) are both Lipschitz averages of window sums. Converting one into the other is a partial-summation exercise (INFERRED).
- Sign: (G) bounds the excess of the identity class. The K-guard tests nonidentity classes, so it needs a deficit bound for the identity class. The two are linked through the zero-free strip (§9 below). For W this costs nothing, because `Arithmetic.md:76` proves "ζ_W has no real zero" in (0,1) via positive theta kernels (written proof).

**Class: (b), with a part of (a).**
- (a) part: (6) supplies the small-prime part now, at O(1) cost in the right norm, and (3) fixes the mean.
- (b) part: the missing estimate is (2) at fixed η = η_J, that is ∫_m^{m+1}(−B)₊ ≪ e^{η_J m}. Equivalently, a one-sided Type-II bound for Σ_k r₀(k)/k·(split-class sum at X/k with kernel J), uniformly over unit cells.

**What to build.**
1. Restate (2) ⇔ (G) at fixed η (the proof already allows it) and record the η ↔ J dictionary.
2. Formalize the bridge (G)_η ⇒ ζ_W ≠ 0 on Re s > 1/2 + η. This is Landau's one-sided argument, with the real-zero exclusion from `Arithmetic.md:76`. Then (G)_η feeds Theorem R.
3. Attack (2)_η as a bilinear problem. The coefficients r₀(k) are theta coefficients (θ_{Q0} − θ_{Q1} = 2η(z)η(23z), as noted in 04 §Overall), so modular input in k is natural. Nothing in the project bounds this sum below the trivial exponent yet.

## 2. Short-interval results ("Painted short intervals") and Prime Windows

**Painted short intervals (VERIFIED).** Source: `short-intervals/README.md:7` and `:111–114`. For the identity class of W, the error in short intervals of length H ≥ X^{3/5+ε} is H/log^A X, uniformly. Two further results:
- an upper bound only, for min(6E, 3Z), at 17/30 + ε;
- a mean square at 1/5 + ε for almost all starts.

These are written proofs that rely on Cossaboom Cor. 10.1, Heath-Brown and Balog–Ono. `README.md:184` reads: "Partial summation over a whole window from the uniform short-interval error gives only O(√X/log^{A*}X) after normalization."

- Gap: the savings are logarithmic. A yardstick window has length about X, and tiling it by short intervals gives total error X/log^A X. The rung needs a power saving of X^{−1/2+25/J}.
- Mapping: two-sided asymptotics on short windows, Frobenius-weighted for W, at no power saving. Feeding them through the window family does not help.
- Class: (e) for the rung. The only way they could help is (b) with a zero-free strip, which is the rung itself.
- Build: nothing useful. Keep them as the unconditional "edge of the trivial regime", as 04 §5 says of `joined_windows_below_power`.

**Prime Windows (VERIFIED).** Source: `tmp/xi-git validation/alpoge-super-zeta/gaussian-prime-windows/README.md`. The Lean conclusion is `quartic_rh_of_archived_gaussian_prime_only_windows (hD) (hcut)`, where hcut is "for every 1/2 < θ < 1 … the corrected prime-only ramp is at most Cx^θ throughout [Y, Y^{1+δ}]". Two side results are also Lean-checked: a finite-knot check ("checking at endpoints and prime powers suffices") and a lower-window variant.

- Gap: hcut is open.
- Mapping: a one-sided window criterion, in the same family as excursions.
- Class: (c).
- Build: the finite-knot lemma is the formal tool for passing from prefix bounds to bounds over a whole window. It is worth reusing in the formalization of Theorem R.

## 3. Green Grid pricing (GreenGridPowers) — the most useful finding

Source: `tmp/xi-git verification/liu-cylinder/research/green-grid/`.

**Exact statements (VERIFIED).**
- `GreenGridPowers.md:23–26`: T_F(n,3) ≤ C_F·n^{−3920/3923} eventually; for 0 ≤ p < 1, T_F(n,r) ≤ C·n^{−p} eventually; one J = 100000 handles all 3 ≤ r ≤ 3923.
- `:70–79`: T_F ≤ (C/ε)·n^{rε−1}, and the strict margin 51r < (1−p)(2J+100). Status: Lean-checked, but the inputs come through `Recovery.control_of_matrix Recovery.matrix_obstruction`. Line 31 says obtaining the arithmetic input without that machinery remains a distinct problem.
- **`GreenGrid.mass_bound`, `GreenGridStrip.lean:139–142`.** This is a Lean theorem with standard axioms (`#print axioms`; per 07 the replay passed). If the continuation g of ζ_K is nonzero on Re z > β (with 1/2 ≤ β < 1), then for every β < t < 1:

    |d·Σ_{p≤m, p split in K} log p − m| ≤ C·m^t   for all m ≥ 1.

  `score_bound` (`:155–158`) gives the dyadic cell version. The growth hypothesis is discharged by `FieldPolynomial.growth hg` (`GreenGridDecay.lean:45–46`).
- `GreenGridTail.lean:10–17, 76, 97`: `tail_iff : TailBudget F ↔ DedekindZetaRH F`.
- `tail_passes` (`:28`) gives BoundedTail r C ⇒ `RouteA.passes F k (r−1)` for every k > 1.
- `RouteA.zero_bound` (`RouteA.lean:100–103`) gives passes κ δ ⇒ Re w ≤ 1/2 + κ/(1+δ).

**Consequences (INFERRED, by composing the statements above).**
1. **Theorem R's Step 3 is already in Lean for the split class and for ℚ.**
   - README §6 says Theorem R "needs Chebotarev with an error term under a zero-free hypothesis, which neither Mathlib nor the project states". The project does state it, for complete splitting: `mass_bound`.
   - With K = ℚ it is the prime number theorem with error m^t under a strip for ζ. That covers the whole ℚ guard.
   - For K = W, applying `mass_bound` to W, to F = ℚ(√−23) and to ℚ gives all three S₃ class sums. The reason is that 1_{3-cycle} = 1_{A₃} − 1_{1} and 1_{transposition} = 1 − 1_{A₃}, and A₃ is normal. This works whenever the class indicators lie in the span of indicators of normal subgroups.
   - For a general group, per-class bounds still need Hecke L-functions over K^⟨g⟩, or a mean-over-g guard (§9).
2. **A fixed-rung criterion owned by the project, using split primes only.**
   - BoundedTail(r) ⇒ ζ_F ≠ 0 on Re s > 1/2 + 1/r, by `tail_passes` and `zero_bound` with k ↓ 1.
   - Conversely, a strip at β with 1/2 + (1−p)/r > β gives T_F(n,r) → 0, by `rate_of_pair`.
   - So BoundedTail(r) is equivalent to the strip at 1/2 + 1/r up to an endpoint band, and hence to MarginGuard at J ≈ 51r/2 − 50. It is a split-class, dyadic, one-sided (deficit side), weighted-L¹ average with a **bounded** budget C, required only cofinally in n.
   - This is the weakest averaged form of the yardstick found in the project.

**Mapping.**
- `mass_bound` gives a two-sided prefix bound for one Frobenius class (the identity), with exponent t > β, uniform in m. Partial summation against φ gives exactly the window bound of Step 3.
- T_F consumes one-sided dyadic window bounds; it does not produce them.

**Class.**
- `mass_bound`: (b). Given the zero-free strip, it supplies the yardstick for ℚ and for the split class with no new analysis. For S₃ fields such as W it supplies all classes.
- T_F and TailBudget: (c), an equivalent rung-level reformulation in averaged form.
- The pricing direction (telescoping): (d), used downstream of the strip.

**What to build.**
- A partial-summation lemma: prefix bound ⇒ φ-window bound, uniformly over the window family. The finite-knot lemma of §2 and `strictPrefix_main_term` are the starting points.
- The normal-subgroup decomposition for S₃.
- Check whether the closures of `RouteA` and `GreenGridTail` are free of OpenAI modules (UNKNOWN).

## 4. Excursions

Source: `tmp/xi-git validation/prime-cylinder/SexticCountExcursions.lean`. All statements below are Lean-checked, with `#print axioms` at the end of the file.
- `actual_volume_closed_form` (`:120–124`): sexticSmallerDiskVolume δ U ≤ 4·min(maxExcursion F 1 N, maxExcursion F (−1) N)·(U+2)·e^{−U/2}.
- `CofinalExcursions` (`:143–146`): for every ε ∈ (0, 1/2) there is a δ > 0 and cofinal windows U on which one of the two directions satisfies ExcursionAtMost … e^{(1/2+ε)U}.
- `sexticRH_of_excursions` (`:148`) and `off_line_forces_rise_and_drop` (`:169–172`).

The walk F counts primes with weight c_p = 1 − r_p = −χ_std(Frob_p) (04 §1, VERIFIED there).

- Gap: no bound on the rise or the drop. The trivial and prime-ideal-theorem bounds give D = e^{(1+δ)U − o(U)}, that is ε = 1/2 − o(1).
- Mapping:
  - An excursion is a signed window sum: the difference of the walk between two points inside [e^U/2, e^{(1+δ)U}].
  - It sees only the 2-dimensional character χ_std, through L(s, ψ). It misses the sign character χ_{−23} and ζ.
  - A one-sided bound on every subwindow is stronger than a bound on the window total.
  - At fixed ε, the proof of `sexticRH_of_excursions` passes through `sextic_rh_of_cofinal_volumes` with κ = 2ε·…. The fixed-ε version should give the strip at 1/2 + O(ε) (INFERRED; not checked line by line).
- Class: (c). It is a reformulation of the χ_std part, with an exact converse.
- Build: to contribute to the guard for W it must be combined with a bound for χ_{−23}, which is a Dirichlet character, and for ζ. The fixed-ε form should be stated, and its η ↔ J dictionary recorded.

## 5. Joins

Source: `GreenBlockVolume.lean:104–109`. `CofinalLongAndJoin P ↔ CofinalSexticVolumes`, Lean-checked. `PrimeHornOutsideIn.lean:15–25` gives joinCost = excess variation, and 04 §3 shows 0 ≤ area − longAndJoin ≤ 4b(b − a).
- Gap: the same as excursions.
- Mapping: it localizes the difficulty in the sign coherence of the block nets, through the identity cost = (Σ|d_j| − |Σd_j|)/2.
- Class: (c).
- Build: nothing unless a new estimate on the block nets appears.

## 6. Prime-pair overlap and sparse rows

**Exact statements (VERIFIED).** Source: `work/lean-night/quaternion/forward/`.
- `partition` (`GreenGridApart.lean:15–16`): apartPairs + closePairs = (Σw)².
- `close_bound` (`GreenGridClose.lean:70–71`): closePairs at radius b^92 ≤ e²/48.
- `charge` (`GreenGridRows.lean:65–67`): selected ≤ 3L²(1+L)/b · e² for any rows of at most 3b^99 partners.
- `negligible` (`:82`): this is eventually ≤ ε.
- `split_rows` (`GreenGridDense.lean:22–25`): remaining + selected = (W − A)².
- `forced` (`:37–40`): Excess ⇒ response ≥ (1−ε)e².

**Role in the forward translation.**
- In `margin_of_rows`, a failed margin gives W − A ≥ αe. `split_rows` turns the response into (W − A)² − D_R(t), and `charge` caps D_R(t) by εe²/2. Excess therefore forces many survivors.
- In `rows_of_margin`, any sparse R is allowed.
- The bound on D_R uses only w_p ≤ log p/p, Σ w ≤ L(1+L) (harmonic sum) and the row cardinality. These are trivial counts of integers with no prime-distribution content.
- The third clause of `Pass` (`GreenGridApart.lean:63–67`, `wide`): deleting any 3·m·b^97 ≈ √X/b³ primes costs ≤ e/4. So the guard cannot see prime-pair correlations below the square-root scale.

- Gap: the linear quantity W − A is untouched.
- Class: (d).
- Build: none for the bound. A pair-correlation input at distances between √X and X would be a new kind of estimate. On average it is governed by the zeros again, as 04 §7 notes.

## 7. Forcing

**Exact statements (VERIFIED).**
- `GreenGrid.vanish` (`GreenGridScale.lean:28–34`): Guard and PrimeAnalytic of the **mean weight over a family j : G → Gal** ⇒ residue r z = 0 for cutoff J < Re z < 1.
- `AxisMean.select` (`AxisMean.lean:46–54`): a pole of the mean weight at ρ with Re ρ > 1/2 + 51/(2J+100) ⇒ ∃k, for every q, eventually ∃g, H with Smoothed (excess).
- `GreenMix.forced` (`GreenMixForce.lean:16–19`): Z(w) = 0 ⇒ e^{ka} < pos(…) eventually, for k < R(Re w − 1/2).
- `RouteA.forced` (`RouteA.lean:62–65`) has the same shape.

- Direction: from a zero to an excess.
- Two structural contributions (INFERRED):
  1. They turn cofinal criteria into eventual ones, so a supplier only has to succeed cofinally.
  2. `vanish` and `select` act on the **mean** weight over a family of directions. The forward direction therefore never needs per-g information beyond "some g fails". A MeanGuard (one inequality for the mean over g ≠ 1) should still imply the strip. Its converse needs only θ_ℚ and θ_split, which is exactly what `mass_bound` supplies. Liu p. 33, as quoted in `Landmarks.md:24–25`, gives the residue of the mean over H \ {1} as (ord ζ_L/d − ord ζ_K/n)/(t−1).
- Class: (d), plus (c) for point 2.
- Build: define a MeanGuard, prove its forward direction with `select` at G = Unit and the averaged weight, and prove its reverse direction from `mass_bound`. This removes per-class Chebotarev from Theorem R entirely.

## 8. Baire widths

**Exact statement (VERIFIED).** `fixed_width_of_local` (`BaireWidths.lean:13–18`).
- Hypotheses: G : ℕ → Set ℝ, and for every n and every 0 < a < b < 1 some δ ∈ (a, b) has G n ∈ 𝓝 δ. That is, good widths are **stable** (an open condition) and dense in every subinterval, at every lateness n.
- Conclusion: one δ ∈ (l, r) lies in every G n.

- The parameter is a continuous **window width** δ, which the volume, excursion and join criteria have.
- Persistence: it combines with quantitative estimates only by choosing the width, and a quantitative estimate normally holds for all widths at once.
- For MarginGuard the free continuous parameter is α, and the good α at one power form an up-set. The window structure is fixed by P (c, core ⊆ L), and q is an integer.
- Class: (c) for the width criteria; (e) for the margin.
- Build: nothing.

## 9. Integrated deficit, survivors, and Liu's C(T)

**Exact statements (VERIFIED).**
- `GreenGridDirect.md:74–81`, a written proof replayed in Lean through `GreenQuatGuardExchange` and `GreenQuatGuardFlow`. Failure of the guard forces

    log q·∫_{−2 log b}^{2 log b} (B_h(u) − h/d)₊ du ≥ c(c−h)h·log m·e,

  where B_h(u) is **exactly a yardstick window sum** of log-length h ≤ c.
- `rows_iff_margin` (`GreenGridTranslate.lean:68`) and `area_iff_rows`: survivor ⇔ RowCheck ⇔ MarginGuard.

**Reading.**
- The contrapositive is a sufficient condition for the guard: the L¹ average over u of the positive part of the window excess should be at most κ·e, with κ = c(c−h)hJ/(4 log q) (INFERRED). Admissibility forces c²J ≤ 2, so κ ≤ h/(2 log q).
- This is the "weaker average form" of the yardstick: a positive part rather than the full value, an average over all window positions rather than each one, and a constant times e rather than o(e).
- An off-line zero at β > β_J still violates it, because forcing (§7) shows the excess is eventually present everywhere. So it does not lower the exponent.
- It does let mean-value tools act: Cauchy–Schwarz to a mean square over u, and Parseval or the explicit formula there.

**Liu's C(T).** `list-boundary/README.md:34` defines C(T) = sup Q₊/E. Per 06 (VERIFIED there), Liu's Theorem 12.2 gives exponent α = sup(Re ρ − 1/2), and boundedness ⇔ α = 0.
- C(T) = o(T) is therefore RH strength.
- C(T) = O(e^{(η+ε)T}) at a fixed η is the strip at 1/2 + η, which is a rung (INFERRED).

- Class: (c).
- Build: state the integrated test as a standalone sufficient condition for the guard, and pair it with `mass_bound` through Cauchy–Schwarz. That gives a second proof route for Theorem R that never needs per-window uniformity.

## 10. Other material

- **Zhuang Theorem 75, (186)** (`Landmarks.md:11`): an external, unverified manuscript. It is unlabelled (ℚ only) and conditional on a bound B₀ for the minima. "We have not verified the author's tensor estimates" (`:3`). It bears on the ℚ half only. Class: (e) until it is checked.
- **Liu Input 1.1 monotonicity** (`Landmarks.md:22`): for Liu's kernel, one endpoint works for every g at once. Class: (c). It is useful if per-g bounds are used.
- **`Landmarks.md:50`**: a bound O(R^{−1/2}(log R)^N) on the unnormalized difference for **every** large R would, by telescoping along qʲR, give the same order for the reading. Selected points do not suffice. This is the same telescoping as PrimeCofactors (2) ⇒ (G).
- **Dottie spire, Super Zeta rotations**: `block_marks_bound` keeps the rotations within O(1/p) of the identity (04 §6, VERIFIED there). They are exact encodings. Class: (e).
- **Signed prime pairs / PairBudget** (04 §7): a mean-square bound; it controls both signs and is stronger than needed. Class: (c).

## Summary table

| Construction | Exact statement (file:line) | Contribution to the window bound | Class | What to build |
|---|---|---|---|---|
| GreenGrid.mass_bound | `GreenGridStrip.lean:139–142`, Lean: strip at β ⇒ \|d·θ_split(m) − m\| ≤ C·m^t, t > β | Step 3 of Theorem R for ℚ and for the split class. For S₃ fields, all classes via normal subgroups | (b): the missing estimate is the strip itself | Partial-summation lemma to φ-windows; S₃ class decomposition |
| MeanGuard (vanish/select on means) | `GreenGridScale.lean:28–34`, `AxisMean.lean:46–54` | Forward direction needs only the mean over g ≠ 1, so the converse needs only θ_ℚ and θ_split | (c) | Define MeanGuard; forward via select at G = Unit; reverse via mass_bound |
| TailBudget / BoundedTail(r) | `GreenGridTail.lean:14–17, 28, 97`; `RouteA.lean:100–103` | Fixed-rung equivalent (strip at 1/2 + 1/r): split-only, one-sided, L¹-averaged, bounded budget, cofinal | (c) | State the fixed-r equivalence; check the OAI closure |
| PrimeCofactors (6) | `PrimeCofactors.md:118–124`, written proof | Removes p ≤ N^{2/3} at O(1) cost in L²(m, m+1) | (a), easy part | Formalize the Poisson/Bessel estimate |
| PrimeCofactors (2) ⇔ (G) | `PrimeCofactors.md:27–32, 176–185`; `SingleWidth.md:9–12`, open | Works η by η; (G)_{η_J} is rung-strength for the identity class of W | (b): (2) at η = η_J | Fixed-η statement; Landau bridge to the strip; bilinear bound on B |
| PrimeCofactors (3) | `PrimeCofactors.md:38–43`, proved | Mean of B has the favourable sign | (a), mean only | none |
| W has no real zeros | `Arithmetic.md:76`, written proof | Removes the sign obstruction, so one-sided bounds of either sign give the strip | (a) | Formalize (theta positivity) |
| Short-interval (painted) results | `short-intervals/README.md:7, 111–114, 184` | Log savings only | (e) | none |
| Prime Windows | `gaussian-prime-windows/README.md` (Lean conclusion) | One-sided window criterion; finite-knot lemma | (c) | Reuse the knot lemma |
| T_F pricing / telescoping | `GreenGridPowers.md:23–26, 70–79` | Consumes one-sided dyadic bounds | (d) | none |
| Excursions | `SexticCountExcursions.lean:120–124, 143–148, 169–172` | One-sided subwindow bound for χ_std only | (c) | Fixed-ε form; combine with χ_{−23} and ζ |
| Joins | `GreenBlockVolume.lean:104–109` | Equivalence; localizes to block-net sign coherence | (c) | none |
| Pair overlap / sparse rows | `GreenGridRows.lean:65–67, 82`; `GreenGridDense.lean:22–25, 37–40`; `GreenGridApart.lean:15–16, 63–67` | Trivial counting; (W − A)² untouched | (d) | none |
| Forcing | `GreenMixForce.lean:16–19`; `select`; `vanish` | Zero ⇒ excess; cofinal ⇒ eventual | (d), plus (c) for means | see MeanGuard |
| Baire widths | `BaireWidths.lean:13–18` | Width choice only | (c)/(e) | none |
| Integrated deficit | `GreenGridDirect.md:74–81` | L¹-average sufficient test, κ·e budget | (c) | State it as a standalone test; pair with mass_bound |
| Liu C(T) | `list-boundary/README.md:34`; 06 | o(T) is RH; a fixed exponent is a rung | (c) | none |

## Verdicts on the seven earlier claims

1. **PrimeCofactors: partly supported.** (6) removing p ≤ N^{2/3} at O(1) cost is VERIFIED, and so are (2) ⇔ (G) and the "open" label. "RH strength" holds only for the all-η form. The equivalence works η by η, so (G)_{η_J} is exactly one rung, not RH.
2. **Excursions: supported.** The bound is unconditional and exact as stated. Nothing in the project bounds the rise or drop better than the trivial or prime-ideal-theorem bound. The phrase "exponent 1/2 − o(1)" should read "ε = 1/2 − o(1) in the criterion". Also note that excursions see only χ_std.
3. **Joins: supported.**
4. **Pair overlap: supported.** The close and sparse pair bounds are trivial integer counts, and (W − A)² is untouched (`split_rows`). The deleted pairs, within √X/b³, are invisible to the guard by `wide`.
5. **Forcing: supported for the direction, but incomplete.** It misses two structural uses: the cofinal-to-eventual upgrade, and the mean-over-g form, which reduces the per-class input Theorem R needs.
6. **Baire: supported.** The lemma's parameter is a window width; for α the good sets are nested, so liminf α*_k < 1 is exactly the condition.
7. **Numerics: the conclusion stands, but the stated reason is overstated.** A per-term ratio x^{0.000255} is not a bound on the statistic. The sound argument is different: a violating zero must lie above the verified height, where its normalized contribution is about x^{a}/|ρ|, and no finite computation determines an asymptotic exponent. The project's own data also contradict reading the maxima as decreasing. `Proofs/library/bd7c4145…md:247` reports a rebound to 1.7202 at m = 13,360,686,397, above the 1.271 of the previous range. The statistic there is (S_m)₊²/D_m, not an excursion maximum.
