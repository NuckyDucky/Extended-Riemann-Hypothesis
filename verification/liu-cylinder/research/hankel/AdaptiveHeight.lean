import CylinderIntegration

/-!
# Slowly growing coefficient bounds

The same fixed polynomial gives a whole ray of integer rows. Multiples
that just fit the current ceiling force quadratic excess in every frame.
The positive direction has an exponentially small relative allowance.
-/
noncomputable section
namespace FieldTarget.CylinderThesis

open Filter Topology NumberField ArtinPrimitiveRootsConjecture Finset
open NewtonReview.SquareTest.PrimeExpansion Oriented PrimeHorn.InnerPaint.Opening

def multiple (k : ℕ) (z : ℕ → ℤ) (i : ℕ) := (k:ℤ) * z i

theorem row_of_height {N n H : ℕ} {z : ℕ → ℤ} (hz : ∀ i ≥ N, z i = 0)
    (hN : N ≤ n + 1) (hH : H ≤ n) (hb : ∀ i, (z i).natAbs ≤ H) :
    ∃ q : Row n, coefficients q = z ∧ fits H q := by
  have hh (i : Fin (n+1)) : z i.val ∈ Finset.Icc (-(n:ℤ)) (n:ℤ) := by
    rw [Finset.mem_Icc]
    have := hb i.val
    omega
  let q : Row n := fun i => ⟨z i.val,hh i⟩
  have he : coefficients q = z := by
    ext i
    by_cases hi : i < n+1
    · simp [coefficients,hi,q]
    · simp [coefficients,hi,hz i (by omega)]
  refine ⟨q,he,?_⟩
  intro i
  rw [vector,he,liftInt,abs_le]
  have := hb i
  have hi : -(H:ℤ) ≤ z i ∧ z i ≤ (H:ℤ) := by omega
  exact_mod_cast hi

/-- Keep the geometric tail to get a constant independent of the row length. -/
theorem energy_height {n H : ℕ} {q : Row n} (hq : fits H q) (r : ℕ) :
    energy r (vector q) + 4/3 * ((H:ℝ)/2^r)^2 ≤ 4/3 * (H:ℝ)^2 := by
  induction r with
  | zero => simp [energy]
  | succ r ih =>
    have h : (vector q r/2^r)^2 ≤ ((H:ℝ)/2^r)^2 := by
      apply sq_le_sq.mpr
      rw [abs_div,abs_div,abs_of_nonneg (Nat.cast_nonneg H : 0 ≤ (H:ℝ))]
      exact div_le_div_of_nonneg_right (hq r) (abs_nonneg _)
    rw [show energy (r+1) (vector q) = energy r (vector q) + (vector q r / 2^r)^2
      by simp only [energy,sum_range_succ],pow_succ (2:ℝ) r,← div_div]
    linarith only [h,ih]

variable (K : Type) [Field K] [NumberField K]

theorem gap_multiple (k : ℕ) (z : ℕ → ℤ) (n : ℕ) :
    Gap K (multiple k z) n = (k:ℝ)^2 * Gap K z n := by
  rw [← finite_gap, ← finite_gap]
  unfold form
  rw [mul_sum]
  refine sum_congr rfl fun e _ => ?_
  simp only [liftInt,multiple,Int.cast_mul,Int.cast_natCast]
  ring

/-- Under the field condition one index works for all ceilings and masks. -/
theorem quiet (h : DedekindZetaRH K) :
    ∀ᶠ n : ℕ in atTop, ∀ H : ℕ, ∀ q : Row n, fits H q → ∀ m,
      excess K m q ≤ (99/100)^n * (4/3) * (H:ℝ)^2 := by
  filter_upwards [eventual_test K h] with n hn H q hq m
  apply (envelope_iff K n H (fun _ => m) _).mpr _ q hq
  intro p hp
  have he : energy (n+1) (vector p) ≤ 4/3 * (H:ℝ)^2 :=
    (le_add_of_nonneg_right (by positivity)).trans (energy_height hp (n+1))
  have hh := mul_le_mul_of_nonneg_left he (show (0:ℝ) ≤ (99/100)^n by positivity)
  unfold vector at hh
  unfold Gap
  linarith only [hn (liftInt (coefficients p)),hh]

private theorem fit_scale {D H : ℕ} (hd : 0 < D) (h : D ≤ H) :
    (1 / ((2:ℝ)*D)^2) * (H:ℝ)^2 ≤ ((H / D : ℕ) : ℝ)^2 := by
  have hk : 1 ≤ H / D := Nat.div_pos h hd
  have hn : H ≤ H / D * (2 * D) := by
    have hm := Nat.mod_lt H hd
    have he := Nat.mod_add_div H D
    nlinarith [Nat.mul_le_mul_right D hk]
  have ht : (H:ℝ) ≤ ((H / D : ℕ) : ℝ) * (2 * (D:ℝ)) := by exact_mod_cast hn
  rw [one_div,inv_mul_le_iff₀ (by positivity : 0 < ((2:ℝ)*D)^2),
    mul_comm,← mul_pow]
  exact pow_le_pow_left₀ (by positivity) ht 2

/-- A single, finitely supported polynomial works before the height is
chosen. Its multiple gives a bad row for each ceiling in the full range. -/
theorem loud (h : ¬ DedekindZetaRH K) :
    ∃ N D : ℕ, 0 < D ∧ ∃ z : ℕ → ℤ, (∀ i ≥ N, z i = 0) ∧
      ∀ᶠ n : ℕ in atTop, ∀ H : ℕ, D ≤ H → H ≤ n →
        ∃ q : Row n, coefficients q = multiple (H/D) z ∧ fits H q ∧
          ∀ m, (1 / ((2:ℝ)*D)^2) * (H:ℝ)^2 < excess K m q := by
  obtain ⟨N,z,hz,hg⟩ := fixed_failure K h (show (0:ℝ) ≤ 1 by norm_num)
  let D := (∑ i ∈ range N, (z i).natAbs) + 1
  have hd : 0 < D := Nat.succ_pos _
  have hb (i : ℕ) : (z i).natAbs ≤ D := by
    by_cases hi : i < N
    · exact (single_le_sum (f := fun i => (z i).natAbs) (fun _ _ => Nat.zero_le _)
        (mem_range.mpr hi)).trans (Nat.le_succ _)
    · simp [hz i (le_of_not_gt hi)]
  refine ⟨N,D,hd,z,hz,?_⟩
  filter_upwards [hg,eventually_ge_atTop N] with n hn hN H hD hH
  let k := H / D
  have hk : 0 < k := Nat.div_pos hD hd
  have hmk (i : ℕ) : (multiple k z i).natAbs ≤ H := by
    rw [multiple,Int.natAbs_mul,Int.natAbs_natCast]
    exact (Nat.mul_le_mul_left k (hb i)).trans (Nat.div_mul_le_self H D)
  obtain ⟨q,hq,hf⟩ := row_of_height (N := N) (z := multiple k z)
    (fun i hi => by simp [multiple,hz i hi]) (by omega) hH hmk
  refine ⟨q,hq,hf,?_⟩
  intro m
  rw [excess_eq,hq,gap_multiple,lt_neg]
  apply lt_of_le_of_lt (min_le_left _ _)
  have hp : 0 < (k:ℝ)^2 := by positivity
  have hm : (1 / ((2:ℝ)*D)^2) * (H:ℝ)^2 ≤ (k:ℝ)^2 := fit_scale hd hD
  linarith only [mul_lt_mul_of_pos_left hn.2 hp,hm]

/-- The allowed coefficient height can diverge as slowly as desired.
Only arbitrarily late successes are required at each positive tolerance. -/
theorem slowly_growing (H : ℕ → ℕ) (hH : Tendsto H atTop atTop)
    (hn : ∀ᶠ n in atTop, H n ≤ n) (pick : ∀ n, Row n → ℕ → Bool) :
    DedekindZetaRH K ↔ ∀ ε : ℝ, 0 < ε → ∃ᶠ n : ℕ in atTop,
      ∀ q : Row n, fits (H n) q → excess K (pick n q) q ≤ ε * (H n:ℝ)^2 := by
  constructor
  · intro h ε hε
    have ht := (tendsto_pow_atTop_nhds_zero_of_lt_one
      (by norm_num : (0:ℝ) ≤ 99/100) (by norm_num)).mul_const (4/3)
    rw [zero_mul] at ht
    apply Eventually.frequently
    filter_upwards [quiet K h,ht.eventually_lt_const hε] with n hq he q hfit
    exact (hq (H n) q hfit (pick n q)).trans
      (mul_le_mul_of_nonneg_right he.le (sq_nonneg _))
  · intro h
    by_contra hbad
    obtain ⟨_,D,hd,z,_,hh⟩ := loud K hbad
    obtain ⟨n,hpass,hrow,hD,hu⟩ := ((h (1 / ((2:ℝ)*D)^2) (by positivity)).and_eventually
      (hh.and ((hH.eventually (eventually_ge_atTop D)).and hn))).exists
    obtain ⟨q,_,hq,he⟩ := hrow (H n) hD hu
    exact (he (pick n q)).not_ge (hpass q hq)

end FieldTarget.CylinderThesis
end
#print axioms FieldTarget.CylinderThesis.quiet
#print axioms FieldTarget.CylinderThesis.loud
#print axioms FieldTarget.CylinderThesis.slowly_growing
