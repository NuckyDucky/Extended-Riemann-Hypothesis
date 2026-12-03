import PrimeHornFrobeniusCountBound
import SexticRootWindow

namespace PrimeHorn.Triples
noncomputable section
open Filter Finset Set MeasureTheory FieldTarget DyadicPrimeWindow
open SuperZetaResearch.LiuComparison SuperZetaResearch.Discriminant23SplitMass
open SuperZeta.CylinderWindowStability
open private score_integrable envelope_integral from SuperZeta.CylinderWindowStability
open private logWindow_eq_pulses from PrimeHornSexticWindow
open private nat_log_step_nonneg from PrimeHornFrobeniusCountBound

/-- A step of an unweighted prefix, restored to its actual log weight. -/
def logStep (F : ℕ → ℝ) (n : ℕ) := (F (n+1)-F n)*Real.log n

theorem log_prefix_bound (F : ℕ → ℝ) {B : ℝ} (hf : ∀ n, |F n| ≤ B) (m : ℕ) :
    |∑ i ∈ range (m+1), logStep F i| ≤ 2*B*Real.log m := by
  let f (n : ℕ) := Real.log (n:ℝ)
  have abel (k : ℕ) : (∑ i ∈ range (k+1), logStep F i) =
      F (k+1)*f k - ∑ i ∈ range k, F (i+1)*(f (i+1)-f i) := by
    induction k with
    | zero => simp [logStep,f]
    | succ k ih =>
      rw [sum_range_succ, ih, sum_range_succ (f := fun i => F (i+1)*(f (i+1)-f i))]
      change _ + (F (k+1+1)-F (k+1))*f (k+1) = _
      ring
  have tel (k : ℕ) : ∑ i ∈ range k, (f (i+1)-f i) = f k := by
    induction k with
    | zero => simp [f]
    | succ k ih => rw [sum_range_succ,ih]; ring
  have hc : |∑ i ∈ range m, F (i+1)*(f (i+1)-f i)| ≤ B*f m := by
    apply (abs_sum_le_sum_abs _ _).trans
    rw [← tel m, Finset.mul_sum]
    apply sum_le_sum
    intro i _
    have hi := nat_log_step_nonneg i
    rw [abs_mul, abs_of_nonneg (show 0 ≤ f (i+1)-f i from hi)]
    exact mul_le_mul_of_nonneg_right (hf _) hi
  rw [abel]
  refine (abs_sub _ _).trans ?_
  rw [abs_mul, abs_of_nonneg (show 0 ≤ f m from Real.log_natCast_nonneg m)]
  have h₁ := mul_le_mul_of_nonneg_right (hf (m+1)) (Real.log_natCast_nonneg m)
  change |F (m+1)| * f m ≤ B*f m at h₁
  dsimp [f] at *
  linarith

private theorem dyadic_prefix_bound (F : ℕ → ℝ) {B : ℝ} (hB : 0 ≤ B)
    (hf : ∀ n, |F n| ≤ B) {u : ℝ} (hu : 0 ≤ u) :
    |logWindow (logStep F) (1/2) u| ≤ 4*B*(u*Real.exp (-(1/2:ℝ)*u)) := by
  let x := Real.exp u
  let m := ⌈x⌉₊-1
  have hx := Real.exp_pos u
  have hm : (m:ℝ) ≤ x := by
    by_cases h : m = 0
    · simpa [h] using hx.le
    · have hk : m < ⌈x⌉₊ := by dsimp [m] at *; omega
      exact (Nat.lt_ceil.mp hk).le
  have prefixBound (k : ℕ) (hk : k ≤ m) :
      |∑ p ∈ range (k+1), logStep F p| ≤ 2*B*u := by
    have hlog : Real.log k ≤ u := by
      by_cases hz : k = 0
      · simpa [hz] using hu
      · simpa [x] using Real.log_le_log (by exact_mod_cast Nat.pos_of_ne_zero hz : 0 < (k:ℝ))
          ((Nat.cast_le.mpr hk).trans hm)
    exact (log_prefix_bound F hf k).trans (mul_le_mul_of_nonneg_left hlog (by positivity))
  change |window (logStep F) x * Real.exp (-(1/2:ℝ)*u)| ≤ _
  rw [dyadicWindow_eq_prefix_difference _ hx,abs_mul,abs_of_pos (Real.exp_pos _)]
  have diff := (abs_sub _ _).trans (add_le_add (prefixBound m le_rfl) (prefixBound (m/2) (Nat.div_le_self _ _)))
  exact (mul_le_mul_of_nonneg_right diff (Real.exp_pos _).le).trans_eq (by ring)

def remainingVolume (F : ℕ → ℝ) (δ U : ℝ) : ℝ :=
  let V := (1+δ)*U
  smaller (score (range (⌊Real.exp V⌋₊+1)) (fun p => discriminant23PrimeLogWeight p-logStep F p)) U V

/-- A uniformly bounded signed counting prefix costs a vanishing amount
in the whole smaller volume. The bound is independent of the right endpoint. -/
theorem remaining_window_bound (F : ℕ → ℝ) {B : ℝ} (hB : 0 ≤ B) (hf : ∀ n, |F n| ≤ B)
    (δ U : ℝ) (hd : 0 ≤ δ) (hU : 0 ≤ U) :
    |remainingVolume F δ U - sexticSmallerDiskVolume δ U| ≤
      8*B*(U+2)*Real.exp (-(1/2:ℝ)*U) := by
  let V := (1+δ)*U
  let N := ⌊Real.exp V⌋₊+1
  let b := discriminant23PrimeLogWeight
  let f := score (range N) (fun p => b p-logStep F p)
  let g := score (range N) b
  have hle : U ≤ V := by dsimp [V]; nlinarith [mul_nonneg hd hU]
  have hN : Real.exp V < (N:ℝ) := by dsimp [N]; push_cast; exact Nat.lt_floor_add_one _
  have point (u : ℝ) (hu : u ∈ Ioc U V) : |f u-g u| ≤ 4*B*(u*Real.exp (-(1/2:ℝ)*u)) := by
    have eqn : f u-g u = -(score (range N) (logStep F) u) := by
      dsimp [f,g,score]
      rw [sum_sub_distrib]
      ring
    rw [eqn,abs_neg,score_eq_pulses]
    exact (logWindow_eq_pulses (logStep F) ((Real.exp_le_exp.mpr hu.2).trans_lt hN)) ▸
      dyadic_prefix_bound F hB hf (hU.trans hu.1.le)
  have henv : IntegrableOn (fun u : ℝ => 4*B*(u*Real.exp (-(1/2:ℝ)*u))) (Ioc U V) :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hle).mp
      ((by fun_prop : Continuous (fun u : ℝ => 4*B*(u*Real.exp (-(1/2:ℝ)*u)))).intervalIntegrable U V)
  have side (a b' : ℝ → ℝ) (ha : IntegrableOn a (Ioc U V)) (hb : IntegrableOn b' (Ioc U V))
      (he : ∀ u, |a u-b' u| = |f u-g u|) :
      |(∫ u in Ioc U V, max (a u) 0) - ∫ u in Ioc U V, max (b' u) 0| ≤
        8*B*(U+2)*Real.exp (-(1/2:ℝ)*U) := by
    have ia := ha.pos_part
    have ib := hb.pos_part
    rw [← integral_sub ia ib, ← Real.norm_eq_abs]
    calc _ ≤ ∫ u in Ioc U V, ‖max (a u) 0-max (b' u) 0‖ := norm_integral_le_integral_norm _
         _ ≤ ∫ u in Ioc U V, 4*B*(u*Real.exp (-(1/2:ℝ)*u)) := by
           apply setIntegral_mono_on (ia.sub ib).norm henv measurableSet_Ioc
           intro u hu
           change |max (a u) 0-max (b' u) 0| ≤ _
           have h := abs_max_sub_max_le_max (a u) 0 (b' u) 0
           rw [sub_self, abs_zero, max_eq_left (abs_nonneg (a u-b' u)), he] at h
           exact h.trans (point u hu)
         _ ≤ (4*B)*(2*(U+2)*Real.exp (-(1/2:ℝ)*U)) := by
           rw [integral_const_mul]
           exact mul_le_mul_of_nonneg_left (envelope_integral hU hle) (by positivity)
         _ = _ := by ring
  have fi : IntegrableOn f (Ioc U V) := score_integrable _ _ hle
  have gi : IntegrableOn g (Ioc U V) := score_integrable _ _ hle
  rw [← SexticRotation.actual_volume_eq]
  change |smaller f U V - smaller g U V| ≤ _
  exact (abs_min_sub_min_le_max _ _ _ _).trans (max_le (side f g fi gi (fun _ => rfl))
    (side (fun u => -f u) (fun u => -g u) fi.neg gi.neg (fun u => by rw [neg_sub_neg,abs_sub_comm])))

end
end PrimeHorn.Triples
#print axioms PrimeHorn.Triples.log_prefix_bound
#print axioms PrimeHorn.Triples.remaining_window_bound
