import LiuAverage
import LiuAverageFactorial

/-!
Transfer of logarithmic interval estimates to the Gaussian on a mesh.
The unpainted term is bounded from above without a distribution
hypothesis. The split term is retained with its original sign.
-/
noncomputable section
namespace FieldTarget.LiuAverage
open Real Finset MeasureTheory LiuPrime

theorem integral_lower {g : ℝ → ℝ} (hg : Integrable g)
    (hd : AntitoneOn g (Set.Ici 0)) {r R : ℝ} (hr : 0 ≤ r) (h : r ≤ R) :
    (R-r)*g R ≤ ∫ x in r..R, g x := by
  have hle := intervalIntegral.integral_mono_on h
    (intervalIntegrable_const (c:=g R)) (hg.intervalIntegrable (μ:=volume))
    (fun x hx => hd (hr.trans hx.1) (hr.trans h) hx.2)
  simpa only [intervalIntegral.integral_const,smul_eq_mul] using hle

/-- A finite form of summation by parts. The coefficients may have either sign. -/
theorem radial_sum {α : Type*} (w r : α → ℝ) (g : ℝ → ℝ) {C : ℝ} (hC : 0 ≤ C)
    (hg : Integrable g) (hd : AntitoneOn g (Set.Ici 0))
    (P : Finset α) (hp : ∀ a ∈ P, 0 ≤ r a)
    (R : ℝ) (hR : 0 ≤ R) (hP : ∀ a ∈ P, r a ≤ R)
    (hc : ∀ t ≥ 0, t < R → (∑ a ∈ P with r a ≤ t, w a) ≤ 2*t + C) :
    (∑ a ∈ P, w a*g (r a)) + (2*R+C - ∑ a ∈ P, w a)*g R ≤
      C*g 0 + 2*(∫ x in (0:ℝ)..R, g x) := by
  classical
  induction P using Finset.strongInductionOn generalizing R with
  | _ P ih =>
    rcases P.eq_empty_or_nonempty with h|h
    · subst P
      simp only [sum_empty]
      linarith only [integral_lower hg hd le_rfl hR,
        mul_le_mul_of_nonneg_left (hd (by simp : (0:ℝ) ∈ Set.Ici 0) hR hR) hC]
    obtain ⟨a,ha,hm⟩ := P.exists_max_image r h
    have hr := hp a ha
    have ht := hP a ha
    have hh : ∀ t ≥ 0, t < r a → (∑ p ∈ P.erase a with r p ≤ t, w p) ≤ 2*t + C := by
      intro t ht0 hta
      have e : (P.erase a).filter (fun p => r p ≤ t) = P.filter (fun p => r p ≤ t) := by
        ext p
        by_cases hpa : p = a
        · simp [hpa, not_le.mpr hta]
        · simp [hpa]
      rw [e]
      exact hc t ht0 (hta.trans_le ht)
    have hi := ih (P.erase a) (erase_ssubset ha)
      (fun p h => hp p (mem_of_mem_erase h)) (r a) hr
      (fun p h => hm p (mem_of_mem_erase h)) hh
    have hg' := integral_lower hg hd hr ht
    have had := intervalIntegral.integral_add_adjacent_intervals
      (hg.intervalIntegrable (a:=0) (b:=r a)) (hg.intervalIntegrable (b:=R))
    have hw : (2*r a+C - ∑ p ∈ P, w p)*g R ≤ (2*r a+C - ∑ p ∈ P, w p)*g (r a) := by
      rcases ht.eq_or_lt with e|hlt
      · rw [e]
      · have he := hc (r a) hr hlt
        rw [filter_true_of_mem hm] at he
        exact mul_le_mul_of_nonneg_left (hd hr hR ht) (sub_nonneg.mpr he)
    rw [← add_sum_erase P w ha] at hw
    rw [← add_sum_erase P (fun p => w p*g (r p)) ha,← add_sum_erase P w ha]
    linarith only [hi, hg', had, hw]

theorem gaussian_sum {α : Type*} (w r : α → ℝ) {C v : ℝ} (hC : 0 ≤ C) (hv : 0 < v)
    (P : Finset α) (hp : ∀ a ∈ P, 0 ≤ r a)
    (R : ℝ) (hR : 0 ≤ R) (hP : ∀ a ∈ P, r a ≤ R)
    (hc : ∀ t ≥ 0, t ≤ R → (∑ a ∈ P with r a ≤ t, w a) ≤ 2*t + C) :
    (∑ a ∈ P, w a * gaussian v (r a)) ≤ 1 + C / √(2*π*v) := by
  let b := 1/(2*v)
  let g (x : ℝ) := exp (-b*x^2)
  have hb : 0 < b := by unfold b; positivity
  have hg : Integrable g := integrable_exp_neg_mul_sq hb
  have hd : AntitoneOn g (Set.Ici 0) := by
    intro x hx y _ hxy
    exact exp_monotone (mul_le_mul_of_nonpos_left
      (pow_le_pow_left₀ hx hxy 2) (neg_nonpos.mpr hb.le))
  have htop := hc R hR le_rfl
  rw [filter_true_of_mem hP] at htop
  have hs := radial_sum w r g hC hg hd P hp R hR hP (fun t ht hlt => hc t ht hlt.le)
  have hint : (∫ x in (0:ℝ)..R, g x) ≤ √(2*π*v)/2 := by
    rw [intervalIntegral.integral_of_le hR]
    calc
      _ ≤ ∫ x in Set.Ioi (0:ℝ), g x :=
        setIntegral_mono_set hg.integrableOn (Filter.Eventually.of_forall
          (fun x => (exp_pos _).le))
          (Filter.Eventually.of_forall fun x (h : x ∈ Set.Ioc (0:ℝ) R) => h.1)
      _ = √(2*π*v)/2 := by
        unfold g
        rw [integral_gaussian_Ioi, show π/b = 2*π*v by unfold b; field_simp]
  have hg0 : g 0 = 1 := by simp [g]
  have ht := mul_nonneg (sub_nonneg.mpr htop) (show 0 ≤ g R from (exp_pos _).le)
  have hroot : 0 < √(2*π*v) := by positivity
  have he (x : ℝ) : gaussian v x = g x / √(2*π*v) := by
    unfold gaussian g b
    rw [show -x^2/(2*v) = -(1/(2*v))*x^2 by ring]
  simp only [he,← mul_div_assoc,← sum_div]
  rw [div_le_iff₀ hroot,add_mul,one_mul,div_mul_cancel₀ _ hroot.ne']
  rw [hg0] at hs
  linarith only [hs,hint,ht]

theorem rational_upper (P : Finset Nat.Primes) {u v R : ℝ} (hu : 0 ≤ u) (hv : 0 < v)
    (hR : 0 ≤ R) (hP : ∀ p ∈ P, |log p.val-u| ≤ R) :
    (∑ p ∈ P, log p.val / p.val * gaussian v (log p.val-u)) ≤ 1+(1+log 4)/√(2*π*v) := by
  have hh : 0 ≤ 1 + log 4 := by have := log_nonneg (by norm_num : (1:ℝ) ≤ 4); linarith
  have h (t : ℝ) (ht : 0 ≤ t) (_ : t ≤ R) :
      (∑ p ∈ P with |log p.val-u| ≤ t, log p.val / p.val) ≤ 2*t + (1+log 4) := by
    rw [show 2*t = (u+t)-(u-t) by ring]
    apply interval_weight _ (by linarith) (by linarith)
    intro p hp
    have he := abs_le.mp (mem_filter.mp hp).2
    constructor <;> linarith
  have he := gaussian_sum (fun p : Nat.Primes => log p.val/p.val)
    (fun p => |log p.val-u|) hh hv P (fun _ _ => abs_nonneg _) R hR hP h
  simpa only [gaussian,sq_abs] using he

def fluctuation (δ T : ℝ) : ℝ := (1+log 4)/√(2*π*(δ^2/10^12*T))

/-- An unconditional bound on the unpainted prime contribution. -/
theorem total_upper {δ T : ℝ} (hd : 0 < δ) (hδ : δ ≤ 1/16) (hT : 0 < T)
    {i : ℕ} (hi : (i:ℝ)/T ≤ δ*T) {P : Finset Nat.Primes} (hs : support δ T i P) :
    LiuDifference.total P (LiuDifference.term δ T i) ≤ 1 + fluctuation δ T := by
  have hu : 0 ≤ T - (i:ℝ)/T := by
    linarith [mul_le_mul_of_nonneg_right hδ hT.le]
  have hp (p : Nat.Primes) (h : p ∈ P) : |log p.val - (T-(i:ℝ)/T)| ≤ δ*T/20000 := by
    rw [sub_sub_eq_add_sub,add_sub_right_comm]
    exact (hs p).mp h
  apply le_trans _ (rational_upper P hu (v:=δ^2/10^12*T) (by positivity) (by positivity) hp)
  apply sum_le_sum
  intro p _
  have hpr : (0:ℝ) < p.val := by exact_mod_cast p.property.pos
  have hlog := log_natCast_nonneg p.val
  unfold LiuDifference.term
  apply mul_le_mul_of_nonneg_right _ (by unfold gaussian; positivity)
  have hh : ((p.val:ℝ)-1)/p.val^2 ≤ 1/(p.val:ℝ) := by
    field_simp
    linarith
  simpa only [one_div,inv_mul_eq_div] using mul_le_mul_of_nonneg_right hh hlog

variable (K : Type) [Field K] [NumberField K]

/-- The complete splitting correction is kept with its original sign. -/
theorem upper_with_split {δ T : ℝ} (hd : 0 < δ) (hδ : δ ≤ 1/16) (hT : 0 < T)
    {i : ℕ} (hi : (i:ℝ)/T ≤ δ*T) {P : Finset Nat.Primes} (hs : support δ T i P) :
    (mass K δ T i P - 1/2) * LiuDifference.scale K ≤
      fluctuation δ T + theta * (1 / Module.finrank ℚ K -
        LiuDifference.splitMass K P (LiuDifference.term δ T i)) := by
  rw [mass,sub_mul,LiuDifference.normalize,LiuDifference.discrepancy]
  linarith only [total_upper hd hδ hT hi hs]

end FieldTarget.LiuAverage
end
#print axioms FieldTarget.LiuAverage.radial_sum
#print axioms FieldTarget.LiuAverage.gaussian_sum
#print axioms FieldTarget.LiuAverage.rational_upper
#print axioms FieldTarget.LiuAverage.total_upper
#print axioms FieldTarget.LiuAverage.upper_with_split
