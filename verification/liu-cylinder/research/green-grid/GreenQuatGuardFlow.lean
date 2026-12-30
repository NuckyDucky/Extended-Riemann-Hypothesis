import GreenQuatGuard

/-! Apply the arithmetic exchange on every moving subinterval of H.
The final integral runs over one ordinary short-interval prime sum.
Its integrand has no dependence on H, L, or their partitions. -/
noncomputable section
namespace GreenQuatGuard
open MeasureTheory Real Finset Filter NumberField
open OAI.NumberTheory.ExtendedRiemannHypothesis.Primes
open scoped Classical
variable {q : ℕ} {P : ScaleParams} (s : Scale q P)
variable {K : Type} [Field K] [NumberField K] (g : Gal(K/ℚ))

def err (h t : ℝ) :=
  back (pool s) (primeWeight g⁻¹) (center s) 0 h t - h / Module.finrank ℚ K

def excess (h t : ℝ) := max (err s g h t) 0

theorem err_meas {α : Type} [MeasurableSpace α] (μ : Measure α) [IsFiniteMeasure μ]
    {f : α → ℝ} (hf : Measurable f) (h : ℝ) :
    Integrable (fun t => err s g h (f t)) μ := by
  unfold err back
  refine Integrable.sub (integrable_finsetSum _ fun p _ => ?_) (integrable_const _)
  simp only [box, Set.indicator_apply]
  refine ((integrable_const (μ := μ) (primeWeight g⁻¹ p)).indicator
    (hf (measurableSet_Icc (a := 0+center s p) (b := h+center s p)))).congr (Filter.Eventually.of_forall fun t => ?_)
  simp only [Set.indicator_apply, Set.mem_preimage]

def slot (h : ℝ) (i : ℝ × ℝ) := Set.Icc (log i.1) (log i.2-h)

theorem rect (h : ℝ) (i j : ℝ × ℝ) :
    Integrable (Function.uncurry (fun a t => excess s g h (t-a)))
      ((volume.restrict (slot h i)).prod (volume.restrict (slot 0 j))) := by
  unfold slot
  exact (err_meas s g _ (measurable_snd.sub measurable_fst) h).pos_part

theorem strip {a h : ℝ} (hh : 0 ≤ h) (hex : s.Excess g)
    (hH : ∀ t ∈ Set.Icc a (a+h), exp t ∈ s.H.carrier) :
    h * (s.b/s.m) ≤
      ∑ j ∈ s.L.intervals, ∫ t in slot 0 j, excess s g h (t-a) := by
  have h1 : (∫ _t in Set.Icc a (a+h), log q / Module.finrank ℚ K + (s.b:ℝ)/s.m) ≤
      ∫ t in Set.Icc a (a+h), forward s.L (pool s) (primeWeight g⁻¹) (center s) t :=
    setIntegral_mono_on (integrableOn_const (by simp))
      (integrable_finsetSum _ fun _ _ => integrable_finsetSum _ fun _ _ => box_int _ _ _ _ _)
      measurableSet_Icc (fun t ht => (hex _ (hH t ht)).trans (from_core s g (hH t ht)))
  rw [setIntegral_const,Real.volume_real_Icc_of_le (le_add_of_nonneg_right hh),
    smul_eq_mul,add_sub_cancel_left,bridge,mul_add] at h1
  have ht : h*(log q/Module.finrank ℚ K) =
      ∑ j ∈ s.L.intervals, (log j.2-log j.1)*(h/Module.finrank ℚ K) := by
    rw [← sum_mul,← Band.logLength,s.regL.fundamental.length]
    ring
  rw [ht,add_comm,← le_sub_iff_add_le,← sum_sub_distrib] at h1
  apply h1.trans
  refine sum_le_sum fun j hj => ?_
  simp only [slot,sub_zero]
  have hm := err_meas s g (volume.restrict (Set.Icc (log j.1) (log j.2)))
    (measurable_id.sub measurable_const) h (f := fun t : ℝ => t-a)
  have he := setIntegral_mono_on hm hm.pos_part measurableSet_Icc (fun _ _ => le_max_left _ _)
  have hid (t : ℝ) : err s g h (t-a) =
      back (pool s) (primeWeight g⁻¹) (center s) a (a+h) t - h/Module.finrank ℚ K := by
    unfold err back
    congr 1
    refine sum_congr rfl fun p _ => ?_
    simp only [box,Set.indicator_apply,Set.mem_Icc]
    split_ifs <;> first | rfl | grind
  apply le_trans _ he
  simp_rw [hid]
  unfold back
  rw [integral_sub (integrable_finsetSum _ fun _ _ => box_int _ _ _ _ _)
    (integrableOn_const (by simp)),setIntegral_const,
    Real.volume_real_Icc_of_le (log_le_log (s.L.pos j hj) (s.L.lt j hj).le),smul_eq_mul]

theorem compressed {h : ℝ} (h0 : 0 ≤ h) {t : ℝ}
    (ht : t ∈ Set.Icc (-log s.b) (log s.b)) :
    (∑ i ∈ s.H.intervals, ∫ a in slot h i, excess s g h (t-a)) ≤
      ∫ u in Set.Icc (-2*log s.b) (2*log s.b), excess s g h u := by
  let D := Set.Icc (-log s.b) (log s.b)
  let U (i : ℝ × ℝ) := Set.Ioc (log i.1) (log i.2-h)
  have hm : IntegrableOn (fun a => excess s g h (t-a)) D :=
    (err_meas s g (volume.restrict D) (f := fun a => t-a)
      (measurable_const.sub measurable_id) h).pos_part
  have sb : 0 < (s.b:ℝ) := by exact_mod_cast s.b_pos
  have sub (i) (hi : i ∈ s.H.intervals) : U i ⊆ D := by
    intro x hx
    have hlo := (s.regH.subset (s.H.interval_subset hi ⟨le_rfl,(s.H.lt i hi).le⟩)).1
    have hhi := (s.regH.subset (s.H.interval_subset hi ⟨(s.H.lt i hi).le,le_rfl⟩)).2
    have hlo' : -log s.b ≤ log i.1 := by simpa [one_div] using log_le_log (by positivity) hlo
    exact ⟨hlo'.trans hx.1.le,hx.2.trans ((sub_le_self _ h0).trans
      (log_le_log ((s.H.pos i hi).trans (s.H.lt i hi)) hhi))⟩
  have dis : Set.Pairwise (↑s.H.intervals) (fun i j => Disjoint (U i) (U j)) := by
    intro i hi j hj hij
    apply Set.disjoint_left.mpr
    intro x hx hy
    rcases s.H.separated _ hi _ hj hij with h'|h'
    · have he := log_le_log ((s.H.pos i hi).trans (s.H.lt i hi)) h'
      exact hy.1.not_ge (hx.2.trans ((sub_le_self _ h0).trans he))
    · have he := log_le_log ((s.H.pos j hj).trans (s.H.lt j hj)) h'
      exact hx.1.not_ge (hy.2.trans ((sub_le_self _ h0).trans he))
  have hs : (⋃ i ∈ s.H.intervals, U i) ⊆ D :=
    Set.iUnion₂_subset fun i hi => sub i hi
  have he := setIntegral_mono_set hm (Filter.Eventually.of_forall
    (fun _ => le_max_right _ _)) (Filter.Eventually.of_forall hs)
  rw [integral_biUnion_finset _ (s := U) (fun _ _ => measurableSet_Ioc) dis
    (fun i hi => hm.mono_set (sub i hi))] at he
  simp only [slot, integral_Icc_eq_integral_Ioc]
  apply he.trans
  have hl : -log s.b ≤ log s.b := ht.1.trans ht.2
  unfold D
  rw [integral_Icc_eq_integral_Ioc,← intervalIntegral.integral_of_le hl,
    intervalIntegral.integral_comp_sub_left (excess s g h) t,
    intervalIntegral.integral_of_le (by linarith only [hl] : t - log s.b ≤ t - -log s.b),
    ← integral_Icc_eq_integral_Ioc,← integral_Icc_eq_integral_Ioc]
  refine setIntegral_mono_set (err_meas s g _ (f := id) measurable_id h).pos_part
    (Filter.Eventually.of_forall fun _ => le_max_right _ _) ?_
  refine Filter.Eventually.of_forall fun x hx => ?_
  exact ⟨by linarith only [ht.1,hx.1],by linarith only [ht.2,hx.2]⟩

theorem integrated {h : ℝ} (h0 : 0 ≤ h) (hc : h ≤ P.c) (hex : s.Excess g) :
    (P.c * log s.m) * ((P.c-h) * (h * (s.b/s.m))) ≤
      log q * ∫ u in Set.Icc (-2*log s.b) (2*log s.b), excess s g h u := by
  have sb : 0 < (s.b:ℝ) := by exact_mod_cast s.b_pos
  let A (i j : ℝ × ℝ) := ∫ a in slot h i, ∫ t in slot 0 j, excess s g h (t-a)
  have step (i) (hi : i ∈ s.H.intervals) :
      (P.c-h) * (h * (s.b/s.m)) ≤ ∑ j ∈ s.L.intervals, A i j := by
    have starts (a) (ha : a ∈ slot h i) (t) (ht : t ∈ Set.Icc a (a+h)) :
        exp t ∈ s.H.carrier := by
      apply s.H.interval_subset hi
      refine ⟨(log_le_iff_le_exp (s.H.pos i hi)).mp (ha.1.trans ht.1),?_⟩
      apply (le_log_iff_exp_le ((s.H.pos i hi).trans (s.H.lt i hi))).mp
      linarith only [ht.2,ha.2]
    have he := setIntegral_mono_on (μ := volume) (s := slot h i)
      (f := fun _ => h * (s.b/s.m))
      (g := fun a => ∑ j ∈ s.L.intervals, ∫ t in slot 0 j, excess s g h (t-a))
      (integrableOn_const (by simp [slot]))
      (integrable_finsetSum _ fun j _ => (rect s g h i j).integral_prod_left)
      measurableSet_Icc (fun a ha => strip s g h0 hex (starts a ha))
    erw [setIntegral_const,Real.volume_real_Icc,smul_eq_mul,integral_finsetSum _
        (fun j _ => (rect s g h i j).integral_prod_left)] at he
    refine le_trans ?_ he
    exact mul_le_mul_of_nonneg_right (le_trans (by linarith only [s.regH.length i hi])
      (le_max_left _ _)) (by positivity)
  let M := ∫ u in Set.Icc (-2*log s.b) (2*log s.b), excess s g h u
  have tail (j) (hj : j ∈ s.L.intervals) :
      ∑ i ∈ s.H.intervals, A i j ≤ (log j.2-log j.1)*M := by
    have ht (t) (ht : t ∈ slot 0 j) : t ∈ Set.Icc (-log s.b) (log s.b) := by
      have hlo := (s.regL.subset (s.L.interval_subset hj ⟨le_rfl,(s.L.lt j hj).le⟩)).1
      have hhi := (s.regL.subset (s.L.interval_subset hj ⟨(s.L.lt j hj).le,le_rfl⟩)).2
      have hlo' : -log s.b ≤ log j.1 := by simpa [one_div] using log_le_log (by positivity) hlo
      exact ⟨hlo'.trans ht.1,ht.2.trans ((sub_le_self _ le_rfl).trans
        (log_le_log ((s.L.pos j hj).trans (s.L.lt j hj)) hhi))⟩
    have he := setIntegral_mono_on (μ := volume) (s := slot 0 j)
      (f := fun t => ∑ i ∈ s.H.intervals, ∫ a in slot h i, excess s g h (t-a))
      (g := fun _ => M)
      (integrable_finsetSum _ fun i _ => (rect s g h i j).integral_prod_right)
      (integrableOn_const (by simp [slot]))
      measurableSet_Icc (fun t hu => compressed s g h0 (ht t hu))
    erw [setIntegral_const,integral_finsetSum _
        (fun i _ => (rect s g h i j).integral_prod_right),smul_eq_mul] at he
    have hv : volume.real (slot 0 j) = log j.2-log j.1 := by
      simp only [slot,sub_zero]
      exact Real.volume_real_Icc_of_le (log_le_log (s.L.pos j hj) (s.L.lt j hj).le)
    rw [hv] at he
    apply le_trans _ he
    exact (sum_congr rfl (fun i _ => integral_integral_swap (rect s g h i j))).le
  have h₁ := sum_le_sum step
  rw [sum_const,nsmul_eq_mul,sum_comm] at h₁
  have h₂ := sum_le_sum tail
  rw [← sum_mul,← Band.logLength,s.regL.fundamental.length] at h₂
  exact (mul_le_mul_of_nonneg_right s.regH.le_card
    (mul_nonneg (sub_nonneg.mpr hc) (by positivity))).trans (h₁.trans h₂)

#print axioms integrated
#print axioms compressed
#print axioms err_meas
#print axioms rect
#print axioms strip
end GreenQuatGuard
