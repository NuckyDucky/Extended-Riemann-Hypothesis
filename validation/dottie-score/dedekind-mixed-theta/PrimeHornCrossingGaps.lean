import PrimeHornCrossings

/-! A raw cutoff interval with few integer positions has room for only
that many distinct prime entries and exits. This gives a spacing test
for the signed sextic disk volumes. -/
namespace PrimeHorn
open Finset Set SuperZetaResearch.LiuComparison
noncomputable section

private def eventPosition (u : ℝ) (p : ℕ) : ℕ :=
  if u ∈ Ioc (Real.log p) (Real.log (2*(p : ℝ))) then p else 2*p

theorem gainingPrimes_card_le_gap (positive : Bool) (places : PlaceChoices) (N : ℕ)
    {v u : ℝ} (hvu : v ≤ u) :
    (gainingPrimes positive places N v u).card ≤ ⌈Real.exp u⌉₊ - ⌈Real.exp v⌉₊ := by
  let G := gainingPrimes positive places N v u
  have prime {p} (hp : p ∈ G) : Nat.Prime p := by
    have h := (Finset.mem_filter.mp hp).2
    by_contra hn
    simp [shellTerm, pathLogWeight, hn, signedChoice] at h
  have pos {p} (hp : p ∈ G) : (0 : ℝ) < p := Nat.cast_pos.mpr (prime hp).pos
  have maps : MapsTo (eventPosition u) (↑G : Set ℕ)
      (↑(Finset.Ico ⌈Real.exp v⌉₊ ⌈Real.exp u⌉₊) : Set ℕ) := by
    intro p hp
    have h := (Finset.mem_filter.mp hp).2
    have h2 : (0 : ℝ) < 2*(p : ℝ) := by linarith only [pos hp]
    apply Finset.mem_Ico.mpr
    unfold shellTerm at h
    by_cases hU : u ∈ Ioc (Real.log p) (Real.log (2*(p : ℝ)))
    · rw [eventPosition, ite_eq_left hU]
      have hV : v ≤ Real.log p := by
        by_contra! hl
        have hv : v ∈ Ioc (Real.log p) (Real.log (2*(p : ℝ))) := ⟨hl,hvu.trans hU.2⟩
        simp [hU,hv] at h
      exact ⟨Nat.ceil_le.mpr ((Real.le_log_iff_exp_le (pos hp)).mp hV),
        Nat.lt_ceil.mpr ((Real.log_lt_iff_lt_exp (pos hp)).mp hU.1)⟩
    · rw [eventPosition, ite_eq_right hU]
      have hV : v ∈ Ioc (Real.log p) (Real.log (2*(p : ℝ))) := by
        by_contra hf
        simp [hU,hf] at h
      have hl : Real.log (2*(p : ℝ)) < u :=
        lt_of_not_ge fun he => hU ⟨hV.1.trans_le hvu, he⟩
      constructor
      · apply Nat.ceil_le.mpr
        simpa only [Nat.cast_mul,Nat.cast_ofNat] using (Real.le_log_iff_exp_le h2).mp hV.2
      · apply Nat.lt_ceil.mpr
        simpa only [Nat.cast_mul,Nat.cast_ofNat] using (Real.log_lt_iff_lt_exp h2).mp hl
  have inj : (↑G : Set ℕ).InjOn (eventPosition u) := by
    intro p hp q hq eq
    have pp := prime hp
    have pq := prime hq
    unfold eventPosition at eq
    split_ifs at eq with h₁ h₂ h₂
    · exact eq
    · exact False.elim (Nat.not_prime_mul (by decide : 2 ≠ 1) pq.ne_one (eq ▸ pp))
    · exact False.elim (Nat.not_prime_mul (by decide : 2 ≠ 1) pp.ne_one (eq.symm ▸ pq))
    · omega
  simpa only [Nat.card_Ico] using Finset.card_le_card_of_injOn _ maps inj

theorem changeGain_le_raw_gap (positive : Bool) (places : PlaceChoices) (N : ℕ)
    {v u : ℝ} (hvu : v ≤ u) (hu : 0 ≤ u) :
    changeGain positive places N v u ≤ ((⌈Real.exp u⌉₊-⌈Real.exp v⌉₊ : ℕ) : ℝ) * (2*u) :=
  (changeGain_le_prime_count positive places N hvu).trans
    (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (gainingPrimes_card_le_gap positive places N hvu))
      (by linarith))

theorem raw_displacement_abs_le (places : PlaceChoices) (N : ℕ)
    {v u : ℝ} (hvu : v ≤ u) (hu : 0 ≤ u) :
    |shellSum true places N u - shellSum true places N v| ≤
      ((⌈Real.exp u⌉₊-⌈Real.exp v⌉₊ : ℕ) : ℝ) * (2*u) := by
  have minus (t : ℝ) : shellSum false places N t = -shellSum true places N t := by
    unfold shellSum
    rw [← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro p _
    by_cases h : t ∈ Ioc (Real.log p) (Real.log (2*(p : ℝ))) <;> simp [shellTerm,signedChoice,h]
  have hi := (rise_le_changeGain true places N v u).trans (changeGain_le_raw_gap true places N hvu hu)
  have lo := (rise_le_changeGain false places N v u).trans (changeGain_le_raw_gap false places N hvu hu)
  rw [minus,minus] at lo
  exact abs_le.mpr ⟨by linarith only [lo], hi⟩

/-- An unconditional bound between *any* two cuts, including consecutive
completely split primes. Choose the side nonpositive at the first cut. -/
theorem smaller_volume_le_single_gap (places : PlaceChoices) {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    min (posBlock a b) (negBlock a b) ≤ (b-a) *
      (((⌈Real.exp b⌉₊-⌈Real.exp a⌉₊ : ℕ) : ℝ) * (2*b) * Real.exp (-(1/2 : ℝ)*a)) := by
  obtain ⟨N,hN⟩ := exists_nat_gt (Real.exp b)
  let positive := decide (exactTraceReading a ≤ 0)
  have hs : signedChoice positive (exactTraceReading a) ≤ 0 := by
    by_cases h : exactTraceReading a ≤ 0 <;> simp [signedChoice,positive,h,le_of_not_ge]
  have hb := ha.trans hab
  apply smaller_volume_le_of_crossing_gain positive places ha hab (by positivity) hN
  intro u hu
  refine ⟨a,hu.1.le,hs,?_⟩
  have hgap : ((⌈Real.exp u⌉₊-⌈Real.exp a⌉₊ : ℕ) : ℝ) ≤
      ((⌈Real.exp b⌉₊-⌈Real.exp a⌉₊ : ℕ) : ℝ) :=
    Nat.cast_le.mpr (Nat.sub_le_sub_right (Nat.ceil_mono (Real.exp_le_exp.mpr hu.2)) _)
  have hu0 := ha.trans hu.1.le
  exact mul_le_mul ((changeGain_le_raw_gap positive places N hu.1.le hu0).trans
      (mul_le_mul hgap (by linarith only [hu.2]) (by positivity) (by positivity)))
    (Real.exp_le_exp.mpr (by linarith only [hu.1])) (Real.exp_pos _).le (by positivity)

/-- The local charge at integer markers P and Q is quadratic in their
distance with the half-line normalization of the area theorem. -/
theorem smaller_volume_le_marker_gap_sq (places : PlaceChoices) {P Q : ℕ}
    (hP : 0 < P) (hPQ : P ≤ Q) :
    min (posBlock (Real.log P) (Real.log Q)) (negBlock (Real.log P) (Real.log Q)) ≤
      2 * Real.log Q * ((Q : ℝ)-P)^2 / ((P : ℝ)*Real.sqrt P) := by
  have hp : (0 : ℝ) < P := Nat.cast_pos.mpr hP
  have hq : (0 : ℝ) < Q := Nat.cast_pos.mpr (hP.trans_le hPQ)
  have hpq : (P : ℝ) ≤ Q := Nat.cast_le.mpr hPQ
  have raw := smaller_volume_le_single_gap places (Real.log_natCast_nonneg P) (Real.log_le_log hp hpq)
  rw [Real.exp_log hp, Real.exp_log hq, Nat.ceil_natCast, Nat.ceil_natCast, Nat.cast_sub hPQ] at raw
  have hl : Real.log Q-Real.log P ≤ ((Q : ℝ)-P)/P := by
    rw [← Real.log_div hq.ne' hp.ne']
    have est := Real.log_le_sub_one_of_pos (div_pos hq hp)
    linarith [show ((Q : ℝ)-P)/P = (Q : ℝ)/P-1 by field_simp]
  have hs : Real.exp (-(1/2 : ℝ)*Real.log P) = (Real.sqrt P)⁻¹ := by
    rw [neg_mul, Real.exp_neg, Real.sqrt_eq_rpow, Real.rpow_def_of_pos hp, mul_comm]
  rw [hs] at raw
  refine raw.trans ((mul_le_mul_of_nonneg_right hl (by positivity)).trans_eq ?_)
  ring

/-- Join integer marker blocks using their actual painted increments.
The bound holds for every increasing list, including fixed-prime cuts. -/
theorem joined_volume_le_marker_gaps_and_cost (places : PlaceChoices) (p : ℕ → ℕ)
    (hp : Monotone p) (h0 : 0 < p 0) (m N : ℕ) (hN : p m < N) :
    min (posBlock (Real.log (p 0)) (Real.log (p m))) (negBlock (Real.log (p 0)) (Real.log (p m))) ≤
      (∑ j ∈ range m, 2 * Real.log (p (j+1)) * ((p (j+1) : ℝ) - p j)^2 /
          ((p j : ℝ)*Real.sqrt (p j))) +
        joinCost (range m) (fun j => paintedBlockNet (paintedPath (sexticStep places))
          N (Real.log (p j)) (Real.log (p (j+1)))) := by
  have hpos (j : ℕ) : 0 < p j := h0.trans_le (hp (Nat.zero_le j))
  let t (j : ℕ) := Real.log (p j)
  have ht : Monotone t := fun i _ hij => Real.log_le_log (Nat.cast_pos.mpr (hpos i)) (Nat.cast_le.mpr (hp hij))
  have hn : Real.exp (t m) < (N : ℝ) := by
    change Real.exp (Real.log (p m)) < (N : ℝ)
    rw [Real.exp_log (Nat.cast_pos.mpr (hpos m))]
    exact_mod_cast hN
  rw [sextic_partition_min_eq places t ht (Real.log_natCast_nonneg _) m N hn]
  exact add_le_add (Finset.sum_le_sum fun j _ => smaller_volume_le_marker_gap_sq places (hpos j) (hp j.le_succ)) le_rfl

/-- On a whole log window, a previous opposite-side reading within
sqrt(x) integer positions of every raw cutoff x yields a quadratic
bound in log height. The reference sign is fixed over the window. -/
theorem smaller_volume_le_of_sqrt_gaps (positive : Bool) (places : PlaceChoices)
    {U δ : ℝ} (hU : 0 ≤ U) (hδ : 0 < δ)
    (hCross : ∀ u ∈ Ioc U ((1+δ)*U), ∃ v ≤ u,
      signedChoice positive (exactTraceReading v) ≤ 0 ∧
        ((⌈Real.exp u⌉₊ - ⌈Real.exp v⌉₊ : ℕ) : ℝ) ≤ Real.exp (u/2)) :
    sexticSmallerDiskVolume δ U ≤ 2*δ*(1+δ)*U^2 := by
  obtain ⟨N,hN⟩ := exists_nat_gt (Real.exp ((1+δ)*U))
  have hd : 0 ≤ δ*U := mul_nonneg hδ.le hU
  have hab : U ≤ (1+δ)*U := by linarith only [hd]
  have hM : 0 ≤ 2*((1+δ)*U) := by positivity
  have bounds (u : ℝ) (hu : u ∈ Ioc U ((1+δ)*U)) :
      ∃ v ≤ u, signedChoice positive (exactTraceReading v) ≤ 0 ∧
        changeGain positive places N v u * Real.exp (-(1/2 : ℝ)*u) ≤ 2*((1+δ)*U) := by
    obtain ⟨v,hvu,hv,hgap⟩ := hCross u hu
    refine ⟨v,hvu,hv,?_⟩
    have hnon := hU.trans hu.1.le
    have h := (changeGain_le_raw_gap positive places N hvu hnon).trans
      (mul_le_mul_of_nonneg_right hgap (by linarith))
    calc
      _ ≤ (Real.exp (u/2) * (2*u)) * Real.exp (-(1/2 : ℝ)*u) :=
        mul_le_mul_of_nonneg_right h (Real.exp_pos _).le
      _ = (2*u) * Real.exp (u/2 + -(1/2 : ℝ)*u) := by rw [Real.exp_add]; ring
      _ ≤ _ := by rw [show u/2 + -(1/2 : ℝ)*u = 0 by ring, Real.exp_zero, mul_one]; linarith only [hu.2]
  exact (smaller_volume_le_of_crossing_gain positive places hU hab hM hN bounds).trans_eq (by ring)

/-- Cofinal windows of square-root-spaced opposite-side visits suffice.
The arithmetic recurrence of those visits is the hypothesis. -/
theorem cofinal_volumes_of_sqrt_gaps (places : PlaceChoices) {δ : ℝ} (hδ : 0 < δ)
    (h : ∀ U₀ : ℝ, ∃ U ≥ U₀, ∃ positive : Bool, ∀ u ∈ Ioc U ((1+δ)*U), ∃ v ≤ u,
      signedChoice positive (exactTraceReading v) ≤ 0 ∧
        ((⌈Real.exp u⌉₊ - ⌈Real.exp v⌉₊ : ℕ) : ℝ) ≤ Real.exp (u/2)) : CofinalSexticVolumes := by
  intro κ hκ _
  refine ⟨δ,hδ,fun U₀ => ?_⟩
  let C := 2*δ*(1+δ)
  have hC : 0 < C := by dsimp [C]; positivity
  have ev := (isLittleO_pow_exp_pos_mul_atTop 2 hκ).bound (inv_pos.mpr hC)
  obtain ⟨M,hM⟩ := Filter.eventually_atTop.mp ev
  obtain ⟨U,hU,positive,hVisits⟩ := h (max (max U₀ M) 0)
  have hu := (le_max_right (max U₀ M) 0).trans hU
  have hmax := (le_max_left (max U₀ M) 0).trans hU
  have small := hM U ((le_max_right _ _).trans hmax)
  simp only [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg U), abs_of_pos (Real.exp_pos _)] at small
  refine ⟨U,(le_max_left _ _).trans hmax,(smaller_volume_le_of_sqrt_gaps positive places hu hδ hVisits).trans ?_⟩
  calc
    C*U^2 ≤ C*(C⁻¹ * Real.exp (κ*U)) := mul_le_mul_of_nonneg_left small hC.le
    _ = _ := by rw [← mul_assoc, mul_inv_cancel₀ hC.ne', one_mul]

/-- If a right-hand class zero exists, then in every sufficiently late
window each sign must have an excursion whose raw integer distance from
every earlier opposite-side visit exceeds this explicit threshold. -/
theorem zero_forces_long_excursions (places : PlaceChoices) {κ δ : ℝ}
    (hκ : 0 < κ) (hκ1 : κ < 1) (hδ : 0 < δ) {w : ℂ}
    (hw : 1/2+κ < w.re) (hz : FieldTarget.discriminant23CharacterFold w = 0) :
    ∃ U₀ : ℝ, ∀ U ≥ U₀, ∀ positive : Bool, ∃ u ∈ Ioc U ((1+δ)*U), ∀ v ≤ u,
      signedChoice positive (exactTraceReading v) ≤ 0 →
      Real.exp (κ*U) < (δ*U) * (2*u) * ((⌈Real.exp u⌉₊-⌈Real.exp v⌉₊ : ℕ) : ℝ) *
        Real.exp (-(1/2 : ℝ)*u) := by
  obtain ⟨M,hM⟩ := zero_forces_crossing_gain_witness places hκ hκ1 hδ hw hz
  refine ⟨max M 1,fun U hU positive => ?_⟩
  have hpos : 0 < U := lt_of_lt_of_le zero_lt_one ((le_max_right M 1).trans hU)
  obtain ⟨N,hN⟩ := exists_nat_gt (Real.exp ((1+δ)*U))
  obtain ⟨u,hu,h⟩ := hM U ((le_max_left M 1).trans hU) positive N hN
  refine ⟨u,hu,fun v hv hs => ?_⟩
  have e := (h v hv hs).trans_le (mul_le_mul_of_nonneg_right
    (changeGain_le_raw_gap positive places N hv (hpos.le.trans hu.1.le)) (Real.exp_pos _).le)
  exact ((div_lt_iff₀ (mul_pos hδ hpos)).mp e).trans_eq (by ring)

end
end PrimeHorn

#print axioms PrimeHorn.gainingPrimes_card_le_gap
#print axioms PrimeHorn.changeGain_le_raw_gap
#print axioms PrimeHorn.raw_displacement_abs_le
#print axioms PrimeHorn.smaller_volume_le_single_gap
#print axioms PrimeHorn.smaller_volume_le_marker_gap_sq
#print axioms PrimeHorn.joined_volume_le_marker_gaps_and_cost
#print axioms PrimeHorn.smaller_volume_le_of_sqrt_gaps
#print axioms PrimeHorn.cofinal_volumes_of_sqrt_gaps
#print axioms PrimeHorn.zero_forces_long_excursions
