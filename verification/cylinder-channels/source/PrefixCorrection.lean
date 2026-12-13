import PrefixDual
import ChannelDyadic

namespace FieldTarget.PrimePairs.ChannelDyadic

open Real Set MeasureTheory Finset
open scoped Classical
noncomputable section

/-- Jump coefficient after passing to the original log-coordinate measure. -/
def weighted (v : ℕ → ℝ) (p : ℕ) : ℝ := ((p : ℝ)-1)/(p : ℝ)^2 * v p

/-- Dual prefix weights are missing the v(p)/p correction term. -/
def corrected (v : ℕ → ℝ) (p : ℕ) : ℝ := v p - v p/(p : ℝ)

def cylinderEnergy (S : Finset ℕ) (v : ℕ → ℝ) (a b z : ℝ) : ℝ :=
  ∫ x in Icc a b, exp x * (head S (weighted v) x-z)^2

theorem log_div_le_sqrt_difference (n : ℕ) (hn : 0 < n) :
    log (n : ℝ)/(n : ℝ) ≤ 4*(√(n : ℝ) - √((n-1 : ℕ) : ℝ)) := by
  have hp : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
  have hp' : 0 ≤ ((n-1 : ℕ) : ℝ) := by positivity
  have he : ((n-1 : ℕ) : ℝ) = (n : ℝ)-1 := by rw [Nat.cast_sub (Nat.succ_le_of_lt hn), Nat.cast_one]
  have hs := sq_sqrt hp.le
  have hr := sq_sqrt hp'
  have hlog := log_le_sub_one_of_pos (sqrt_pos.2 hp)
  rw [log_sqrt hp.le] at hlog
  have hrle : √((n-1 : ℕ) : ℝ) ≤ √(n : ℝ) := sqrt_le_sqrt (by rw [he]; linarith)
  have h1 : 1 ≤ 2*√(n : ℝ)*(√(n : ℝ) - √((n-1 : ℕ) : ℝ)) := by
    have hm := mul_nonneg (sub_nonneg.mpr hrle) (sub_nonneg.mpr hrle)
    have hr' := hr.trans he
    nlinarith only [hm, hs, hr']
  have hm := mul_le_mul_of_nonneg_right h1 (sqrt_nonneg (n : ℝ))
  apply (div_le_iff₀ hp).mpr
  calc
    log (n : ℝ) ≤ 2*√(n : ℝ) := by linarith only [hlog]
    _ ≤ 4*√(n : ℝ)^2*(√(n : ℝ) - √((n-1 : ℕ) : ℝ)) := by nlinarith only [hm]
    _ = _ := by rw [hs]; ring

theorem sum_sqrt_differences (N : ℕ) :
    (∑ n ∈ range (N+1), (√(n : ℝ) - √((n-1 : ℕ) : ℝ))) = √(N : ℝ) := by
  induction N with
  | zero => simp
  | succ k hk =>
    rw [Finset.sum_range_succ, hk, Nat.succ_sub_one]
    ring

/-- Uniform normalized correction bound for any prescribed finite prime set. -/
theorem correction_sq (S : Finset ℕ) (v : ℕ → ℝ) {D : ℝ} (hD : 0 ≤ D)
    (hprime : ∀ p ∈ S, Nat.Prime p)
    (hv : ∀ p : ℕ, p.Prime → |v p| ≤ D * log (p : ℝ)) (x : ℝ) :
    exp (-x) * (head S (fun p => v p/(p : ℝ)) x)^2 ≤ 16 * D^2 := by
  let A : Finset ℕ := S.filter (fun n : ℕ => log (n : ℝ) ≤ x)
  let N := ⌊exp x⌋₊
  let f : ℕ → ℝ := fun n => √(n : ℝ) - √((n-1 : ℕ) : ℝ)
  have hsub : A ⊆ range (N+1) := by
    intro n hn
    obtain ⟨hnS, hnx⟩ := Finset.mem_filter.mp hn
    have hp : 0 < (n : ℝ) := Nat.cast_pos.mpr (hprime n hnS).pos
    exact Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.le_floor
      ((log_le_iff_le_exp hp).mp hnx)))
  have h0 (n : ℕ) : 0 ≤ f n := by
    exact sub_nonneg.mpr (sqrt_le_sqrt (by exact_mod_cast (Nat.sub_le n 1)))
  have hbound : |head S (fun p => v p/(p : ℝ)) x| ≤ 4*D*√(exp x) := by
    rw [head, ← Finset.sum_filter]
    calc
      _ ≤ ∑ n ∈ A, |v n/(n : ℝ)| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ n ∈ A, 4*D * f n := by
        apply Finset.sum_le_sum
        intro n hn
        have hp := hprime n (Finset.mem_filter.mp hn).1
        have hnpos : 0 < (n : ℝ) := Nat.cast_pos.mpr hp.pos
        rw [abs_div, abs_of_pos hnpos]
        calc
          _ ≤ (D * log (n : ℝ))/(n : ℝ) := div_le_div_of_nonneg_right (hv n hp) hnpos.le
          _ = D*(log (n : ℝ)/(n : ℝ)) := by ring
          _ ≤ D*(4*f n) := mul_le_mul_of_nonneg_left (log_div_le_sqrt_difference n hp.pos) hD
          _ = _ := by ring
      _ = 4*D*(∑ n ∈ A, f n) := (Finset.mul_sum _ _ _).symm
      _ ≤ 4*D*(∑ n ∈ range (N+1), f n) := by
        exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum_of_subset_of_nonneg hsub
          fun n _ _ => h0 n) (by positivity)
      _ ≤ _ := by
        rw [show (∑ n ∈ range (N+1), f n) = √(N : ℝ) from sum_sqrt_differences N]
        exact mul_le_mul_of_nonneg_left
          (sqrt_le_sqrt (Nat.floor_le (exp_nonneg x))) (by positivity)
  rw [← sq_abs]
  calc
    _ ≤ exp (-x) * (4*D*√(exp x))^2 := mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (abs_nonneg _) hbound 2) (exp_nonneg _)
    _ = _ := by
      rw [mul_pow, mul_pow, sq_sqrt (exp_nonneg x), exp_neg]
      field_simp
      ring

theorem head_corrected (S : Finset ℕ) (v : ℕ → ℝ) (x : ℝ) :
    head S v x - head S (corrected v) x = head S (fun n => v n/(n : ℝ)) x := by
  unfold head corrected
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro n _
  split_ifs <;> ring

theorem cylinderEnergy_eq_weighted (S : Finset ℕ) (v : ℕ → ℝ) (a b z : ℝ) :
    cylinderEnergy S v a b z = CylinderBand.Dual.weightedEnergy S
      (fun n => log (n : ℝ)) (weighted v) 0 a b z := by
  simp [cylinderEnergy, CylinderBand.Dual.weightedEnergy, CylinderBand.Dual.F, head]
  rfl

theorem corrected_variance_eq_dual (S : Finset ℕ) (v : ℕ → ℝ)
    (hprime : ∀ p ∈ S, Nat.Prime p) (a b y : ℝ) :
    variance S (corrected v) a b y = CylinderBand.Dual.dualEnergy S
      (fun n => log (n : ℝ)) (weighted v) 0 a b y := by
  have hp (x : ℝ) : head S (corrected v) x =
      CylinderBand.Dual.P S (fun n => log (n : ℝ)) (weighted v) 0 x := by
    unfold head
    change (∑ n ∈ S, if log (n : ℝ) ≤ x then corrected v n else 0) =
      (∑ n ∈ S, if log (n : ℝ) ≤ x then exp (log (n : ℝ)) * weighted v n else 0) - 0*exp x
    rw [zero_mul, sub_zero]
    refine Finset.sum_congr rfl fun n hn => ?_
    have hnpos : 0 < (n : ℝ) := Nat.cast_pos.mpr (hprime n hn).pos
    split_ifs
    · rw [exp_log hnpos, corrected, weighted]
      field_simp
    · rfl
  simp only [variance, CylinderBand.Dual.dualEnergy, density, hp]

/-- Transfer between two centered reciprocal-measure prefix energies. -/
theorem variance_perturb (S : Finset ℕ) (u v : ℕ → ℝ) {a b C : ℝ} (hab : a ≤ b)
    (y : ℝ) (h : ∀ x ∈ Icc a b, exp (-x)*(head S u x-head S v x)^2 ≤ C) :
    variance S u a b y ≤ 2*variance S v a b y + 2*C*(b-a) := by
  let g := fun x => 2*density S v y x + 2*C
  have hI : IntegrableOn g (Icc a b) :=
    ((density_integrable S v a b y).const_mul 2).add continuous_const.integrableOn_Icc
  have hg := setIntegral_mono_on (density_integrable S u a b y) hI
    measurableSet_Icc (fun x hx => show density S u y x ≤ g x from by
      have hs : (head S u x-y)^2 ≤ 2*(head S v x-y)^2+2*(head S u x-head S v x)^2 := by
        nlinarith only [sq_nonneg ((head S v x-y)-(head S u x-head S v x))]
      have hm := mul_le_mul_of_nonneg_left hs (exp_nonneg (-x))
      unfold g density
      linarith only [hm, h x hx,
        show exp (-x) * (2 * (head S v x - y)^2 + 2 * (head S u x - head S v x)^2) =
          2*(exp (-x)*(head S v x-y)^2) + 2*(exp (-x)*(head S u x-head S v x)^2) by ring])
  change variance S u a b y ≤ ∫ x in Icc a b, g x at hg
  unfold g at hg
  rw [integral_add ((density_integrable S v a b y).const_mul 2) continuous_const.integrableOn_Icc,
    integral_const_mul, setIntegral_const, volume_real_Icc_of_le hab, smul_eq_mul] at hg
  rw [mul_comm (b-a) (2*C)] at hg
  exact hg

theorem variance_le_cylinder (S : Finset ℕ) (v : ℕ → ℝ) {D a b : ℝ}
    (hD : 0 ≤ D) (hprime : ∀ p ∈ S, Nat.Prime p) (hab : a ≤ b)
    (hv : ∀ p : ℕ, p.Prime → |v p| ≤ D * log (p : ℝ)) (z : ℝ) :
    ∃ y, variance S v a b y ≤ 2*cylinderEnergy S v a b z + 32*D^2*(b-a) := by
  obtain ⟨y, hy⟩ := CylinderBand.Dual.dual_le_weighted S (fun n => log (n : ℝ))
    (weighted v) 0 hab z
  rw [← corrected_variance_eq_dual S v hprime, ← cylinderEnergy_eq_weighted S v] at hy
  have h := variance_perturb S v (corrected v) hab y (C := 16*D^2)
    (fun x _ => by rw [head_corrected]; exact correction_sq S v hD hprime hv x)
  refine ⟨y, ?_⟩
  linarith only [h, hy]

theorem cylinder_le_variance (S : Finset ℕ) (v : ℕ → ℝ) {D a b : ℝ}
    (hD : 0 ≤ D) (hprime : ∀ p ∈ S, Nat.Prime p) (hab : a ≤ b)
    (hv : ∀ p : ℕ, p.Prime → |v p| ≤ D * log (p : ℝ)) (y : ℝ) :
    ∃ z, cylinderEnergy S v a b z ≤ 2*variance S v a b y + 32*D^2*(b-a) := by
  obtain ⟨z, hz⟩ := CylinderBand.Dual.weighted_le_dual S (fun n => log (n : ℝ))
    (weighted v) 0 hab y
  rw [← corrected_variance_eq_dual S v hprime, ← cylinderEnergy_eq_weighted S v] at hz
  have h := variance_perturb S (corrected v) v hab y (C := 16*D^2)
    (fun x _ => by
      rw [← neg_sub, neg_sq, head_corrected]
      exact correction_sq S v hD hprime hv x)
  refine ⟨z, ?_⟩
  linarith only [h, hz]

end

end FieldTarget.PrimePairs.ChannelDyadic

#print axioms FieldTarget.PrimePairs.ChannelDyadic.log_div_le_sqrt_difference
#print axioms FieldTarget.PrimePairs.ChannelDyadic.sum_sqrt_differences
#print axioms FieldTarget.PrimePairs.ChannelDyadic.correction_sq
#print axioms FieldTarget.PrimePairs.ChannelDyadic.head_corrected
#print axioms FieldTarget.PrimePairs.ChannelDyadic.cylinderEnergy_eq_weighted
#print axioms FieldTarget.PrimePairs.ChannelDyadic.corrected_variance_eq_dual
#print axioms FieldTarget.PrimePairs.ChannelDyadic.variance_perturb
#print axioms FieldTarget.PrimePairs.ChannelDyadic.variance_le_cylinder
#print axioms FieldTarget.PrimePairs.ChannelDyadic.cylinder_le_variance
