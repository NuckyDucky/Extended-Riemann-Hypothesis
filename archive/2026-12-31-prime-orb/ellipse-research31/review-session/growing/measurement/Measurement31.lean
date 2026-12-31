import Calibration31
import RadialContinuous31

/-! A two-circle measurement with no calibration or index arguments. -/
noncomputable section
namespace SuperZeta.UnitGrid31
open Filter Metric MellinFilter31 QuartetShiftContinuation MellinRootPeeling
open scoped Topology

def measuredRoot (Y : ℂ → ℂ) (ρ σ : ℝ) : ℂ :=
  Radial31.decode ‖responseAt Y ρ σ‖

def measuredGain (Y : ℂ → ℂ) (ρ σ : ℝ) : ℂ :=
  jump Y ρ σ / (measuredRoot Y ρ σ)^(-2*quarter 0)

/-- A band may contain any number of cancelled poles. -/
def Sole (A : ℂ → ℂ) (i k j : ℕ) : Prop :=
  i ≤ j ∧ j < k ∧ A (site j) ≠ 0 ∧
    ∀ l ∈ Finset.Ico i k, l ≠ j → A (site l) = 0

theorem band_sum {Y A B : ℂ → ℂ} (ha : AnalyticOnNhd ℂ A (ball 0 1))
    (hb : AnalyticOnNhd ℂ B (ball 0 1)) (hy : through Y A B)
    {i k : ℕ} {ρ σ : ℝ} (h : Annulus i ρ) (g : Annulus k σ) (hik : i ≤ k) :
    jump Y ρ σ = ∑ j ∈ Finset.Ico i k, amplitude j * A (site j) := by
  rw [jump,filtered_mean ha hb hy h,filtered_mean ha hb hy g,
    Finset.sum_Ico_eq_sub _ hik]
  ring

theorem single_band {Y A B : ℂ → ℂ} (ha : AnalyticOnNhd ℂ A (ball 0 1))
    (hb : AnalyticOnNhd ℂ B (ball 0 1)) (hy : through Y A B)
    {i k j : ℕ} {ρ σ : ℝ} (h : Annulus i ρ) (g : Annulus k σ) (hs : Sole A i k j) :
    jump Y ρ σ = amplitude j * A (site j) := by
  rw [band_sum ha hb hy h g (hs.1.trans hs.2.1.le)]
  apply Finset.sum_eq_single_of_mem j (Finset.mem_Ico.mpr ⟨hs.1,hs.2.1⟩)
  intro l hl hj
  rw [hs.2.2.2 l hl hj,mul_zero]

theorem single_response {Y A B : ℂ → ℂ} (ha : AnalyticOnNhd ℂ A (ball 0 1))
    (hb : AnalyticOnNhd ℂ B (ball 0 1)) (hy : through Y A B)
    {i k j : ℕ} {ρ σ : ℝ} (h : Annulus i ρ) (g : Annulus k σ) (hs : Sole A i k j) :
    jump Y ρ σ ≠ 0 ∧ responseAt Y ρ σ = site j := by
  have hn : jump Y ρ σ ≠ 0 := by
    rw [single_band ha hb hy h g hs]
    exact mul_ne_zero (mode_nonzero j 0) hs.2.2.1
  have idA : AnalyticOnNhd ℂ (fun z : ℂ => z) (ball 0 1) := analyticOnNhd_id
  have hd : through (delayed Y) (delayed A) (delayed B) := by
    refine ⟨idA.meromorphicOn.mul hy.1,?_⟩
    filter_upwards [hy.2] with q hq
    simp only [delayed,hq,mul_add,mul_assoc]
  have hs' : Sole (delayed A) i k j := by
    have hn' : site j ≠ 0 := inv_ne_zero (Complex.exp_ne_zero _)
    refine ⟨hs.1,hs.2.1,mul_ne_zero hn' hs.2.2.1,?_⟩
    intro l hl hj
    rw [delayed,hs.2.2.2 l hl hj,mul_zero]
  refine ⟨hn,(div_eq_iff hn).mpr ?_⟩
  rw [single_band (idA.mul ha) (idA.mul hb) hd h g hs',single_band ha hb hy h g hs]
  change amplitude j * (site j * A (site j)) = _
  ring

theorem unlabelled {Y A B : ℂ → ℂ} (ha : AnalyticOnNhd ℂ A (ball 0 1))
    (hb : AnalyticOnNhd ℂ B (ball 0 1)) (hy : through Y A B)
    {i k j : ℕ} {ρ σ : ℝ} (h : Annulus i ρ) (g : Annulus k σ) (hs : Sole A i k j) :
    measuredRoot Y ρ σ = upper j ∧ measuredGain Y ρ σ = A (site j) := by
  have hr : measuredRoot Y ρ σ = upper j := by
    rw [measuredRoot,(single_response ha hb hy h g hs).2,site,Radial31.decode_node]
  refine ⟨hr,?_⟩
  rw [measuredGain,hr,single_band ha hb hy h g hs]
  change amplitude j * A (site j) / amplitude j = _
  exact (div_eq_iff (show amplitude j ≠ 0 from mode_nonzero _ _)).mpr (mul_comm _ _)

theorem direct_sequence :
    ∃ R : ℕ → ℝ, StrictMono R ∧ Tendsto R atTop (𝓝 1) ∧ (∀ j, 0 < R j ∧ R j < 1) ∧
    ∀ Y A B : ℂ → ℂ, AnalyticOnNhd ℂ A (ball 0 1) → AnalyticOnNhd ℂ B (ball 0 1) →
      through Y A B → ∀ i k j, Sole A i k j →
        measuredRoot Y (R i) (R k) = upper j ∧ measuredGain Y (R i) (R k) = A (site j) := by
  obtain ⟨R,hm,ht,h⟩ := radius_sequence
  refine ⟨R,hm,ht,fun j => ⟨(h j).1,(h j).2.1⟩,?_⟩
  intro Y A B ha hb hy i k j hs
  exact unlabelled ha hb hy (h i).2.2 (h k).2.2 hs

theorem site_injective : Function.Injective site := by
  intro i j h
  have hc := congrArg norm h
  rw [site,site,norm_inv,norm_inv] at hc
  exact modulus_order.injective (inv_injective hc)

def fitLine (x y u v q : ℂ) := ((y-q)*u + (q-x)*v)/(y-x)

def estimatedFilter (Y : ℂ → ℂ) (a b c d : ℝ) (q : ℂ) : ℂ :=
  fitLine (responseAt Y a b) (responseAt Y c d)
    (measuredGain Y a b) (measuredGain Y c d) q

theorem affine_recovery {Y A B : ℂ → ℂ} {α β : ℂ} (hA : ∀ q, A q = α + β*q)
    (hb : AnalyticOnNhd ℂ B (ball 0 1)) (hy : through Y A B)
    {i k j l n m : ℕ} {a b c d : ℝ}
    (hi : Annulus i a) (hk : Annulus k b) (hs : Sole A i k j)
    (hl : Annulus l c) (hn : Annulus n d) (ht : Sole A l n m) (hne : j ≠ m) :
    estimatedFilter Y a b c d = A := by
  have ha : AnalyticOnNhd ℂ A (ball 0 1) := by
    rw [show A = fun q => α + β*q from funext hA]
    exact analyticOnNhd_const.add (analyticOnNhd_const.mul analyticOnNhd_id)
  funext q
  rw [estimatedFilter,(single_response ha hb hy hi hk hs).2,(single_response ha hb hy hl hn ht).2,
    (unlabelled ha hb hy hi hk hs).2,(unlabelled ha hb hy hl hn ht).2,fitLine,hA,hA,hA]
  apply (div_eq_iff (sub_ne_zero.mpr (site_injective.ne hne.symm))).mpr
  ring

end SuperZeta.UnitGrid31

#print axioms SuperZeta.UnitGrid31.band_sum
#print axioms SuperZeta.UnitGrid31.single_band
#print axioms SuperZeta.UnitGrid31.single_response
#print axioms SuperZeta.UnitGrid31.unlabelled
#print axioms SuperZeta.UnitGrid31.direct_sequence
#print axioms SuperZeta.UnitGrid31.site_injective
#print axioms SuperZeta.UnitGrid31.affine_recovery
