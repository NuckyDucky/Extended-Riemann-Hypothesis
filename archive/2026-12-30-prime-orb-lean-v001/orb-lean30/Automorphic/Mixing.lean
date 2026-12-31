import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Measure.SeparableMeasure
import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Analysis.PSeries
import Mathlib.Tactic

open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal Topology
noncomputable section
namespace FixedMix
set_option maxHeartbeats 750000

def U : Measure ℝ := volume.restrict (Set.Icc (1:ℝ) 2)
instance : IsProbabilityMeasure U := by
  constructor
  simp [U,Real.volume_Icc]
  norm_num

def law : Measure (ℕ → ℝ) := Measure.infinitePi (fun _ : ℕ => U)
instance : IsProbabilityMeasure law := by unfold law; infer_instance

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- After fixing all other summands, one nearly cancelling coefficient
confines every other such choice to a real interval of length 4δ. -/
theorem small (z v : E) (δ : ℝ) (hd : 0 ≤ δ) :
    U {x : ℝ | ‖z+x • v‖ < δ*‖v‖} ≤ ENNReal.ofReal (4*δ) := by
  let S := {x : ℝ | ‖z+x • v‖ < δ*‖v‖}
  change U S ≤ _
  rcases S.eq_empty_or_nonempty with h|⟨y,hy⟩
  · simp [h]
  change ‖z+y • v‖ < δ*‖v‖ at hy
  have hv : 0 < ‖v‖ := by
    by_contra! h
    exact (mul_nonpos_of_nonneg_of_nonpos hd h).not_gt ((norm_nonneg _).trans_lt hy)
  have hs : S ⊆ Set.Icc (y-2*δ) (y+2*δ) := by
    intro x hx
    change ‖z+x • v‖ < δ*‖v‖ at hx
    have hh := norm_sub_le (z+x • v) (z+y • v)
    rw [add_sub_add_left_eq_sub,←sub_smul,norm_smul,Real.norm_eq_abs] at hh
    have hl : |x-y| < 2*δ := by
      apply lt_of_mul_lt_mul_right _ hv.le
      linarith
    obtain ⟨h₁,h₂⟩ := abs_lt.mp hl
    exact ⟨by linarith,by linarith⟩
  refine (measure_mono hs).trans ?_
  unfold U
  refine (Measure.restrict_le_self _).trans ?_
  rw [Real.volume_Icc,show y+2*δ-(y-2*δ)=4*δ by ring]
#print axioms small

variable [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
def mix (s : Finset ℕ) (V : ℕ → E) (u : ℕ → ℝ) := ∑ j ∈ s, u j • V j

/-- Condition on the complementary finite sum. Only one coordinate has
to be independent of that sum. -/
theorem pivot (s : Finset ℕ) (V : ℕ → E) (i : ℕ) (hi : i ∈ s) (δ : ℝ) (hd : 0 ≤ δ) :
    law {u | ‖mix s V u‖ < δ*‖V i‖} ≤ ENNReal.ofReal (4*δ) := by
  let X (j : ℕ) (u : ℕ → ℝ) := u j • V j
  let R := ∑ j ∈ s.erase i, X j
  let B := {p : E × E | ‖p.1+p.2‖ < δ*‖V i‖}
  have hm : ∀ j, Measurable (X j) := by intro j;unfold X;fun_prop
  have hr : Measurable R := by unfold R;fun_prop
  have hb : MeasurableSet B := measurableSet_lt (by fun_prop) measurable_const
  have hind : iIndepFun X law := by
    exact iIndepFun_infinitePi (P:=fun _ : ℕ => U) (X:=fun j (x : ℝ) => x • V j)
      (by intro j;fun_prop)
  have he : {u | ‖mix s V u‖ < δ*‖V i‖} = (fun u => (R u,X i u)) ⁻¹' B := by
    ext u
    change ‖mix s V u‖ < _ ↔ ‖R u+X i u‖ < _
    unfold mix R X
    rw [Finset.sum_apply,Finset.sum_erase_add _ _ hi]
  have hmX : law.map (X i) = U.map (fun x : ℝ => x • V i) := by
    change law.map ((fun x : ℝ => x • V i) ∘ (fun u : ℕ → ℝ => u i)) = _
    rw [← Measure.map_map (by fun_prop) (by fun_prop)]
    unfold law
    rw [Measure.infinitePi_map_eval]
  have hri : IndepFun R (X i) law :=
    hind.indepFun_finsetSum_of_notMem hm (Finset.notMem_erase i s)
  rw [he,← Measure.map_apply (hr.prodMk (hm i)) hb,
    hri.map_prod_eq_prod_map_map hr.aemeasurable (hm i).aemeasurable,hmX,Measure.prod_apply hb]
  have : IsProbabilityMeasure (law.map R) := ⟨by rw [Measure.map_apply hr MeasurableSet.univ,Set.preimage_univ,measure_univ]⟩
  refine le_trans (b := ∫⁻ _ : E, ENNReal.ofReal (4*δ) ∂law.map R) ?_ (by simp)
  apply lintegral_mono
  intro z
  dsimp only
  rw [Measure.map_apply (by fun_prop) (measurable_prodMk_left hb)]
  exact small z _ δ hd
#print axioms pivot
end FixedMix
namespace FixedMix
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
set_option maxHeartbeats 750000

/-- A maximal pivot and the first Borel–Cantelli lemma give one sequence.
The exceptional events for distinct stages may be dependent. -/
theorem exists_common (F : ℕ → Finset ℕ) (V : ℕ → ℕ → E) :
    ∃ u : ℕ → ℝ, (∀ i, u i ∈ Icc (1:ℝ) 2) ∧
      ∀ᶠ n in atTop, ∀ j ∈ F n, (1/(n:ℝ)^2)*‖V n j‖ ≤ ‖mix (F n) (V n) u‖ := by
  let δ (n : ℕ) := 1/(n:ℝ)^2
  let bad (n : ℕ) := {u | ∃ j ∈ F n, ‖mix (F n) (V n) u‖ < δ n*‖V n j‖}
  have hd (n : ℕ) : 0 ≤ δ n := by unfold δ;positivity
  have hp (n : ℕ) : law (bad n) ≤ ENNReal.ofReal (4*δ n) := by
    rcases (F n).eq_empty_or_nonempty with he|he
    · simp [bad,he]
    obtain ⟨i,hi,hmax⟩ := Finset.exists_max_image (F n) (fun j => ‖V n j‖) he
    refine (measure_mono ?_).trans (pivot (F n) (V n) i hi (δ n) (hd n))
    rintro u ⟨j,hj,hlt⟩
    exact hlt.trans_le (mul_le_mul_of_nonneg_left (hmax j hj) (hd n))
  have hs : Summable (fun n => 4*δ n) := by
    have h : Summable (fun n : ℕ => 1/(n:ℝ)^2) := Real.summable_one_div_nat_pow.mpr (by norm_num)
    simpa [δ] using h.mul_left (4:ℝ)
  have hfinite : (∑' n, law (bad n)) ≠ ∞ := by
    apply ne_top_of_le_ne_top _ (tsum_le_tsum hp)
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun n => mul_nonneg (by norm_num) (hd n)) hs]
    exact ENNReal.ofReal_ne_top
  have hu : ∀ᵐ u ∂law, ∀ i, u i ∈ Icc (1:ℝ) 2 := by
    apply ae_all_iff.mpr
    intro i
    exact (measurePreserving_eval_infinitePi (fun _ : ℕ => U) i).quasiMeasurePreserving.ae
      (ae_restrict_mem measurableSet_Icc)
  obtain ⟨u,hu',hn⟩ := (hu.and (ae_eventually_notMem hfinite)).exists
  refine ⟨u,hu',?_⟩
  filter_upwards [hn] with n hn
  intro j hj
  exact not_lt.mp fun h => hn ⟨j,hj,h⟩
#print axioms exists_common
end FixedMix

namespace FixedMix
open Real
set_option maxHeartbeats 750000
def rate (X : ℕ → ℝ) (n : ℕ) := Real.log (1+X n)/(n:ℝ)
theorem lower_bound {X Y : ℕ → ℝ} {C : ℝ} (hx : ∀ n, 0 ≤ X n) (hy : ∀ n, 0 ≤ Y n)
    (hc : 1 ≤ C) (hl : ∀ᶠ n : ℕ in atTop, X n ≤ C*(n:ℝ)^2*Y n) :
    ∀ᶠ n : ℕ in atTop, rate X n - (Real.log C/n + 2*(Real.log n/n)) ≤ rate Y n := by
  filter_upwards [hl,eventually_ge_atTop 1] with n h hn
  have hn' : (1:ℝ) ≤ n := by exact_mod_cast hn
  have hp : 0 < C := by linarith
  have hq : 0 < (n:ℝ) := by linarith
  have h1 : 1 ≤ C*(n:ℝ)^2 := one_le_mul_of_one_le_of_one_le hc (one_le_pow₀ hn')
  have h2 := Real.log_le_log (show 0 < 1+X n by linarith [hx n])
    (show 1+X n ≤ C*(n:ℝ)^2*(1+Y n) by linarith)
  rw [Real.log_mul (by positivity) (by linarith [hy n] : 1+Y n ≠ 0),
    Real.log_mul hp.ne' (by positivity),Real.log_pow] at h2
  norm_num at h2
  unfold rate
  field_simp
  linarith

theorem upper_bound {X : ℕ → ℝ} {A H : ℝ} (hx : ∀ n, 0 ≤ X n)
    (ha : 0 ≤ A) (hh : 1 ≤ H) (hu : ∀ᶠ n in atTop, X n ≤ A*H^n) :
    ∀ᶠ n : ℕ in atTop, rate X n ≤ Real.log (1+A)/n+Real.log H := by
  filter_upwards [hu,eventually_gt_atTop 0] with n h hn
  have hp : 0 < H := by linarith
  have hq : 0 < (n:ℝ) := by exact_mod_cast hn
  have h2 := Real.log_le_log (show 0 < 1+X n by linarith [hx n])
    (show 1+X n ≤ (1+A)*H^n by linarith [one_le_pow₀ hh (n:=n)])
  rw [Real.log_mul (by positivity) (by positivity),Real.log_pow] at h2
  unfold rate
  field_simp
  linarith

theorem sandwich {Z : ℕ → ℕ → ℝ} {X : ℕ → ℝ} {L : ℕ → ℝ} {A H : ℝ}
    (hs : IsLUB (Set.range L) (Real.log H)) (ha : 0 ≤ A) (hh : 1 ≤ H)
    (hz : ∀ j n, 0 ≤ Z j n) (hr : ∀ j, Tendsto (rate (Z j)) atTop (𝓝 (L j)))
    (hx : ∀ n, 0 ≤ X n) (hu : ∀ᶠ n in atTop, X n ≤ A*H^n)
    (hl : ∀ j, ∃ C : ℝ, 1 ≤ C ∧ ∀ᶠ n in atTop, Z j n ≤ C*(n:ℝ)^2*X n) :
    Tendsto (rate X) atTop (𝓝 (Real.log H)) := by
  apply tendsto_order.mpr
  constructor
  · intro a h
    obtain ⟨_,⟨j,rfl⟩,hj,_⟩ := hs.exists_between h
    obtain ⟨C,hc,hj'⟩ := hl j
    have hlog : Tendsto (fun n : ℕ => Real.log n/(n:ℝ)) atTop (𝓝 0) :=
      Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp tendsto_natCast_atTop_atTop
    have hlim : Tendsto (fun n => rate (Z j) n - (Real.log C/n+2*(Real.log n/n))) atTop
        (𝓝 (L j)) := by
      simpa using (hr j).sub (((tendsto_const_nhds (x:=Real.log C)).div_atTop
        tendsto_natCast_atTop_atTop).add (hlog.const_mul 2))
    filter_upwards [lower_bound (hz j) hx hc hj',hlim.eventually (lt_mem_nhds hj)] with n hn hn'
    exact hn'.trans_le hn
  · intro a h
    have hlim : Tendsto (fun n : ℕ => Real.log (1+A)/n+Real.log H) atTop (𝓝 (Real.log H)) := by
      simpa using ((tendsto_const_nhds (x:=Real.log (1+A))).div_atTop
        (tendsto_natCast_atTop_atTop (R:=ℝ))).add_const (Real.log H)
    filter_upwards [upper_bound hx ha hh hu,hlim.eventually (gt_mem_nhds h)] with n hn hn'
    exact hn.trans_lt hn'
#print axioms sandwich
end FixedMix
namespace FixedMix
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
set_option maxHeartbeats 750000
def wt (j : ℕ) := (1/2:ℝ)^j
def S (s : Finset ℕ) (Z : ℕ → E) := if hs : s.Nonempty then s.sup' hs (fun j => ‖Z j‖) else 0
def V (s : Finset ℕ) (Z : ℕ → E) := Real.sqrt (∑ j ∈ s, wt j ^2 * ‖Z j‖^2)
def R (s : Finset ℕ) (Z : ℕ → E) (u : ℕ → ℝ) := ‖mix s (fun j => wt j • Z j) u‖

theorem wt_bound (s : Finset ℕ) : ∑ j ∈ s, wt j ≤ 2 := by
  have h : Summable wt := summable_geometric_of_lt_one (by norm_num) (by norm_num)
  refine (h.sum_le_tsum s (fun i _ => by unfold wt;positivity)).trans ?_
  unfold wt
  rw [tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
  norm_num

omit [NormedSpace ℝ E] in
theorem S_le (s : Finset ℕ) (Z : ℕ → E) {D : ℝ} (hd : 0 ≤ D) (h : ∀ j ∈ s, ‖Z j‖ ≤ D) :
    S s Z ≤ D := by
  unfold S
  split
  · exact Finset.sup'_le _ _ h
  exact hd

omit [NormedSpace ℝ E] in
theorem le_S (s : Finset ℕ) (Z : ℕ → E) (j : ℕ) (hj : j ∈ s) : ‖Z j‖ ≤ S s Z := by
  rw [S,dite_eq_left (show s.Nonempty from ⟨j,hj⟩)]
  exact Finset.le_sup' (fun i => ‖Z i‖) hj

omit [NormedSpace ℝ E] in
theorem S_nn (s : Finset ℕ) (Z : ℕ → E) : 0 ≤ S s Z := by
  rcases s.eq_empty_or_nonempty with h|⟨j,hj⟩
  · simp [S,h]
  exact (norm_nonneg _).trans (le_S s Z j hj)

omit [NormedSpace ℝ E] in
theorem le_V (s : Finset ℕ) (Z : ℕ → E) (j : ℕ) (hj : j ∈ s) : wt j * ‖Z j‖ ≤ V s Z := by
  apply Real.le_sqrt_of_sq_le
  rw [mul_pow]
  exact Finset.single_le_sum (f := fun i => wt i ^2 * ‖Z i‖^2) (fun i _ => by positivity) hj

omit [NormedSpace ℝ E] in
theorem V_le (s : Finset ℕ) (Z : ℕ → E) {D : ℝ} (hd : 0 ≤ D) (h : ∀ j ∈ s, ‖Z j‖ ≤ D) :
    V s Z ≤ 2*D := by
  apply Real.sqrt_le_iff.mpr
  refine ⟨by positivity,?_⟩
  calc
    _ ≤ ∑ j ∈ s, wt j * D^2 := by
      apply Finset.sum_le_sum
      intro i hi
      have hw : wt i ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
      have hw' : 0 ≤ wt i := by unfold wt;positivity
      exact mul_le_mul (by nlinarith) (pow_le_pow_left₀ (norm_nonneg _) (h i hi) _)
        (sq_nonneg _) hw'
    _ ≤ (2:ℝ)*D^2 := by rw [←Finset.sum_mul];exact mul_le_mul_of_nonneg_right (wt_bound _) (sq_nonneg _)
    _ ≤ _ := by nlinarith [sq_nonneg D]

theorem R_le (s : Finset ℕ) (Z : ℕ → E) {D : ℝ} (hd : 0 ≤ D) (h : ∀ j ∈ s, ‖Z j‖ ≤ D)
    {u : ℕ → ℝ} (hu : ∀ i, u i ∈ Icc (1:ℝ) 2) : R s Z u ≤ 4*D := by
  unfold R mix
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ j ∈ s, wt j * (2*D) := by
      apply Finset.sum_le_sum
      intro i hi
      have hw : 0 ≤ wt i := by unfold wt;positivity
      rw [norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg hw,
        abs_of_nonneg (le_trans zero_le_one (hu i).1),mul_left_comm]
      exact mul_le_mul_of_nonneg_left (mul_le_mul (hu i).2 (h i hi) (norm_nonneg _) (by norm_num)) hw
    _ ≤ 2*(2*D) := by rw [←Finset.sum_mul];exact mul_le_mul_of_nonneg_right (wt_bound _) (by positivity)
    _ = _ := by ring
#print axioms R_le
#print axioms V_le

variable [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]

/-- Finite and countable families. Unused indices may be padded by
identically zero signals. There is no nesting assumption on F. -/
theorem family (F : ℕ → Finset ℕ) (Z : ℕ → ℕ → E) (L : ℕ → ℝ) (H A : ℝ)
    (hF : ∀ j, (∀ᶠ n in atTop, j ∈ F n) ∨ ∀ n, Z n j = 0)
    (hs : IsLUB (Set.range L) (Real.log H)) (ha : 0 ≤ A) (hh : 1 ≤ H)
    (hr : ∀ j, Tendsto (rate (fun n => ‖Z n j‖)) atTop (𝓝 (L j)))
    (hu : ∀ᶠ n in atTop, ∀ j ∈ F n, ‖Z n j‖ ≤ A*H^n) :
    ∃ u : ℕ → ℝ, (∀ j, u j ∈ Icc (1:ℝ) 2) ∧
    Tendsto (rate (fun n => S (F n) (Z n))) atTop (𝓝 (Real.log H)) ∧
    Tendsto (rate (fun n => V (F n) (Z n))) atTop (𝓝 (Real.log H)) ∧
    Tendsto (rate (fun n => R (F n) (Z n) u)) atTop (𝓝 (Real.log H)) := by
  have hp : 0 < H := by linarith
  obtain ⟨u,hui,hlo⟩ := exists_common F (fun n j => wt j • Z n j)
  have hz : ∀ j n, 0 ≤ ‖Z n j‖ := fun _ _ => norm_nonneg _
  refine ⟨u,hui,?_,?_,?_⟩
  · apply sandwich (Z:=fun j n => ‖Z n j‖) hs ha hh hz hr (fun n => S_nn _ _)
    · filter_upwards [hu] with n hn
      exact S_le _ _ (by positivity) hn
    intro j
    refine ⟨1,le_rfl,?_⟩
    rcases hF j with hf|hzj
    case inr =>
      exact Eventually.of_forall fun n => by rw [hzj n,norm_zero]; exact mul_nonneg (by positivity) (S_nn _ _)
    filter_upwards [hf,eventually_ge_atTop 1] with n hn hn'
    rw [one_mul]
    exact (le_S _ _ _ hn).trans (le_mul_of_one_le_left (S_nn _ _)
      (one_le_pow₀ (by exact_mod_cast hn' : (1:ℝ) ≤ n)))
  · apply sandwich (Z:=fun j n => ‖Z n j‖) hs (show 0 ≤ 2*A by positivity) hh hz hr
      (fun n => Real.sqrt_nonneg _)
    · filter_upwards [hu] with n hn
      rw [mul_assoc]
      exact V_le _ _ (by positivity) hn
    intro j
    have hw : 0 < wt j := by unfold wt;positivity
    refine ⟨(wt j)⁻¹,(one_le_inv₀ hw).mpr (pow_le_one₀ (by norm_num) (by norm_num)),?_⟩
    rcases hF j with hf|hzj
    case inr =>
      exact Eventually.of_forall fun n => by rw [hzj n,norm_zero]; exact mul_nonneg (by positivity) (Real.sqrt_nonneg _)
    filter_upwards [hf,eventually_ge_atTop 1] with n hn hn'
    rw [mul_assoc,←div_eq_inv_mul,le_div_iff₀ hw,mul_comm ‖Z n j‖]
    exact (le_V _ _ _ hn).trans (le_mul_of_one_le_left (Real.sqrt_nonneg _)
      (one_le_pow₀ (by exact_mod_cast hn' : (1:ℝ) ≤ n)))
  · apply sandwich (Z:=fun j n => ‖Z n j‖) hs (show 0 ≤ 4*A by positivity) hh hz hr
      (fun n => norm_nonneg _)
    · filter_upwards [hu] with n hn
      rw [mul_assoc]
      exact R_le _ _ (by positivity) hn hui
    intro j
    have hw : 0 < wt j := by unfold wt;positivity
    refine ⟨(wt j)⁻¹,(one_le_inv₀ hw).mpr (pow_le_one₀ (by norm_num) (by norm_num)),?_⟩
    rcases hF j with hf|hzj
    case inr =>
      exact Eventually.of_forall fun n => by rw [hzj n,norm_zero]; exact mul_nonneg (by positivity) (norm_nonneg _)
    filter_upwards [hf,hlo,eventually_gt_atTop 0] with n hn hn' hn0
    have h := hn' j hn
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos hw,one_div,←div_eq_inv_mul,
      div_le_iff₀ (by positivity)] at h
    rw [mul_assoc,←div_eq_inv_mul,le_div_iff₀ hw,mul_comm ‖Z n j‖,mul_comm ((n:ℝ)^2)]
    exact h
#print axioms family
end FixedMix


namespace FixedMix
open Real
theorem family_sup (b H : ℕ → ℝ) (f : ℝ → ℝ) (B : ℝ) (hB : IsLUB (Set.range b) B)
    (hm : ∀ j, H j = f (b j)) (hmon : ∀ j, H j ≤ f B) (hp : ∀ j, 0 < H j)
    (hc : ContinuousAt f B) : IsLUB (Set.range (fun j => Real.log (H j))) (Real.log (f B)) := by
  constructor
  · rintro _ ⟨j,rfl⟩
    exact Real.log_le_log (hp j) (hmon j)
  intro y hy
  by_contra! h
  have ht : Tendsto (fun t => Real.log (f t)) (𝓝 B) (𝓝 (Real.log (f B))) :=
    hc.tendsto.log ((hp 0).trans_le (hmon 0)).ne'
  obtain ⟨_,⟨j,rfl⟩,hj⟩ := ((hB.frequently_nhds_mem (Set.range_nonempty b)).and_eventually
      (ht.eventually (lt_mem_nhds h))).exists
  exact hj.not_ge (by rw [←hm]; exact hy (Set.mem_range_self j))

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
theorem line (s : Finset ℕ) (Z : ℕ → E) (u : ℕ → ℝ) (hu : ∀ j, u j ∈ Icc (1:ℝ) 2)
    (D N : ℝ) (hd : 0 ≤ D) (h : ∀ j ∈ s, ‖Z j‖ ≤ D / N^(1/4:ℝ)) (hn : 0 < N) :
    S s Z ≤ D / N^(1/4:ℝ) ∧ V s Z ≤ 2*D / N^(1/4:ℝ) ∧ R s Z u ≤ 4*D / N^(1/4:ℝ) := by
  rw [mul_div_assoc,mul_div_assoc]
  exact ⟨S_le s Z (by positivity) h,V_le s Z (by positivity) h,R_le s Z (by positivity) h hu⟩
#print axioms family_sup
#print axioms line
end FixedMix
namespace FixedMix
open Real
theorem criterion (E : ℕ → ℝ) (H b C : ℝ) (hc : 0 < C)
    (hoff : b ≠ 0 → 1 < H)
    (growth : Tendsto (rate (fun n => Real.sqrt (E n))) atTop (𝓝 (Real.log H)))
    (mult : b = 0 → ∃ M : ℝ, Tendsto (fun n : ℕ => Real.sqrt n * E n) atTop (𝓝 M)) :
    b = 0 ↔ ∃ᶠ n : ℕ in atTop, E n ≤ C := by
  constructor
  · intro h
    obtain ⟨M,hM⟩ := mult h
    have ht := hM.div_atTop (Real.tendsto_sqrt_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ)))
    apply Eventually.frequently
    filter_upwards [ht.eventually (gt_mem_nhds hc),eventually_gt_atTop (0:ℕ)] with n hn hp
    change Real.sqrt n * E n / Real.sqrt n < C at hn
    rw [mul_div_cancel_left₀ _ (by positivity)] at hn
    exact hn.le
  intro hf
  by_contra h
  have hp := Real.log_pos (hoff h)
  have hu : Tendsto (fun n : ℕ => Real.log (1+Real.sqrt C)/n) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have ha := growth.eventually (lt_mem_nhds (show Real.log H / 2 < Real.log H by linarith))
  have hb := hu.eventually (gt_mem_nhds (show 0 < Real.log H / 2 by positivity))
  obtain ⟨n,hn,h₁,h₂⟩ := (hf.and_eventually (ha.and hb)).exists
  exact (h₂.trans h₁).not_ge (div_le_div_of_nonneg_right
    (Real.log_le_log (by positivity) (add_le_add_right (Real.sqrt_le_sqrt hn) _)) (by positivity))
#print axioms criterion
end FixedMix
namespace FixedMix
open Real
abbrev cauchy := (volume : Measure ℝ).withDensity
  (fun t : ℝ => ENNReal.ofReal ((Real.pi*(1+t^2))⁻¹))
abbrev Signal := Lp ℂ 2 cauchy

set_option maxHeartbeats 1200000 in
theorem cauchy_family (F : ℕ → Finset ℕ) (Z : ℕ → ℕ → Signal)
    (b : ℕ → ℝ) (H : ℝ → ℝ) (B D : ℝ)
    (hF : ∀ j, (∀ᶠ n in atTop, j ∈ F n) ∨ ∀ n, Z n j = 0)
    (hs : IsLUB (Set.range b) B) (hd : 0 ≤ D) (hh : 1 ≤ H B)
    (hc : ContinuousAt H B) (hp : ∀ j, 0 < H (b j)) (hm : ∀ j, H (b j) ≤ H B)
    (hr : ∀ j, Tendsto (rate (fun n => ‖Z n j‖)) atTop (𝓝 (Real.log (H (b j)))))
    (hu : ∀ᶠ n in atTop, ∀ j ∈ F n, ‖Z n j‖ ≤ D / (n:ℝ)^(1/4:ℝ) * H (b j)^n) :
    ∃ u : ℕ → ℝ, (∀ j, u j ∈ Icc (1:ℝ) 2) ∧
    Tendsto (rate (fun n => S (F n) (Z n))) atTop (𝓝 (Real.log (H B))) ∧
    Tendsto (rate (fun n => V (F n) (Z n))) atTop (𝓝 (Real.log (H B))) ∧
    Tendsto (rate (fun n => R (F n) (Z n) u)) atTop (𝓝 (Real.log (H B))) ∧
    (H B = 1 → ∀ᶠ n in atTop,
      S (F n) (Z n) ≤ D / (n:ℝ)^(1/4:ℝ) ∧
      V (F n) (Z n) ≤ 2*D / (n:ℝ)^(1/4:ℝ) ∧
      R (F n) (Z n) u ≤ 4*D / (n:ℝ)^(1/4:ℝ)) := by
  have : Fact ((2:ℝ≥0∞) ≠ ∞) := ⟨by finiteness⟩
  have : SFinite cauchy := by unfold cauchy; infer_instance
  have : SecondCountableTopology Signal := Lp.SecondCountableTopology
  let _ : MeasurableSpace Signal := borel Signal
  have : BorelSpace Signal := ⟨rfl⟩
  have ha : ∀ᶠ n in atTop, ∀ j ∈ F n, ‖Z n j‖ ≤ D*H B^n := by
    filter_upwards [hu,eventually_ge_atTop 1] with n hn hn'
    intro j hj
    have h1 : 1 ≤ (n:ℝ)^(1/4:ℝ) := Real.one_le_rpow (by exact_mod_cast hn') (by norm_num)
    exact (hn j hj).trans (mul_le_mul (div_le_self hd h1)
      (pow_le_pow_left₀ (hp j).le (hm j) n) (pow_nonneg (hp j).le n) hd)
  have hL := family_sup b (fun j => H (b j)) H B hs (fun _ => rfl) hm hp hc
  obtain ⟨u,hui,hS,hV,hR⟩ := family F Z _ (H B) D hF hL hd hh hr ha
  refine ⟨u,hui,hS,hV,hR,?_⟩
  intro he
  filter_upwards [hu,eventually_gt_atTop 0] with n hn hn'
  refine line _ _ _ hui D n hd ?_ (by positivity)
  intro j hj
  exact (hn j hj).trans (mul_le_of_le_one_right (by positivity)
    (pow_le_one₀ (hp j).le ((hm j).trans_eq he)))
#print axioms cauchy_family
end FixedMix

namespace FixedMix
open Real
def boxH (x : ℝ) := ∫ y in Ioc (1/2:ℝ) (3/2), Real.exp (x*y)

theorem continuous_boxH : Continuous boxH := by
  have h := intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
    (μ:=volume) (f:=fun x y : ℝ => Real.exp (x*y)) (by unfold Function.uncurry;fun_prop)
    (1/2) (3/2)
  simpa only [boxH,intervalIntegral.integral_of_le (by norm_num : (1/2:ℝ) ≤ 3/2)] using! h

theorem mono_boxH : Monotone boxH := by
  have hi (x : ℝ) : IntegrableOn (fun y : ℝ => Real.exp (x*y)) (Ioc (1/2:ℝ) (3/2)) :=
    (show Continuous (fun y => Real.exp (x*y)) by fun_prop).integrableOn_Icc.mono_set
      Ioc_subset_Icc_self
  intro x x' h
  apply setIntegral_mono_on (hi x) (hi x') measurableSet_Ioc
  intro y hy
  exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right h (by linarith [hy.1]))

theorem boxH_zero : boxH 0 = 1 := by
  simp [boxH,Real.volume_real_Ioc];norm_num

set_option maxHeartbeats 1200000 in
theorem box_family (F : ℕ → Finset ℕ) (Z : ℕ → ℕ → Signal) (b : ℕ → ℝ) (B D : ℝ)
    (hF : ∀ j, (∀ᶠ n in atTop, j ∈ F n) ∨ ∀ n, Z n j = 0)
    (hs : IsLUB (Set.range b) B) (hd : 0 ≤ D) (hb : ∀ j, 0 ≤ b j)
    (hr : ∀ j, Tendsto (rate (fun n => ‖Z n j‖)) atTop (𝓝 (Real.log (boxH (b j)))))
    (hu : ∀ᶠ n in atTop, ∀ j ∈ F n, ‖Z n j‖ ≤ D / (n:ℝ)^(1/4:ℝ) * boxH (b j)^n) :
    ∃ u : ℕ → ℝ, (∀ j, u j ∈ Icc (1:ℝ) 2) ∧
    Tendsto (rate (fun n => S (F n) (Z n))) atTop (𝓝 (Real.log (boxH B))) ∧
    Tendsto (rate (fun n => V (F n) (Z n))) atTop (𝓝 (Real.log (boxH B))) ∧
    Tendsto (rate (fun n => R (F n) (Z n) u)) atTop (𝓝 (Real.log (boxH B))) ∧
    (B = 0 → ∀ᶠ n in atTop,
      S (F n) (Z n) ≤ D / (n:ℝ)^(1/4:ℝ) ∧
      V (F n) (Z n) ≤ 2*D / (n:ℝ)^(1/4:ℝ) ∧
      R (F n) (Z n) u ≤ 4*D / (n:ℝ)^(1/4:ℝ)) := by
  have h1 (x : ℝ) (hx : 0 ≤ x) : 1 ≤ boxH x := boxH_zero.symm.trans_le (mono_boxH hx)
  have hB : ∀ j, b j ≤ B := fun j => hs.1 (Set.mem_range_self j)
  obtain ⟨u,hu',hS,hV,hR,hline⟩ := cauchy_family F Z b boxH B D hF hs hd
    (h1 B ((hb 0).trans (hB 0))) continuous_boxH.continuousAt
    (fun j => zero_lt_one.trans_le (h1 _ (hb j))) (fun j => mono_boxH (hB j)) hr hu
  exact ⟨u,hu',hS,hV,hR,fun e => hline (e.symm ▸ boxH_zero)⟩
#print axioms box_family
end FixedMix

namespace FixedMix
open Real
/-- Normalization used when the preceding estimate has already divided
the transform by H^N. The penultimate window has N-1 factors. -/
theorem from_square {X H C : ℝ} {N : ℕ} (hn : 3 ≤ N) (hh : 0 < H)
    (hc : 0 ≤ C) (hx : (X/H^N)^2 ≤ C / Real.sqrt ((N:ℝ)-1)) :
    X ≤ Real.sqrt (2*C) / (N:ℝ)^(1/4:ℝ) * H^N := by
  have hn' : (3:ℝ) ≤ N := by exact_mod_cast hn
  have hp : 0 < (N:ℝ) := by linarith
  have hp' : 0 < (N:ℝ)-1 := by linarith
  have hs : Real.sqrt N ≤ 2*Real.sqrt ((N:ℝ)-1) := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow,Real.sq_sqrt hp.le,Real.sq_sqrt hp'.le]
    linarith
  rw [← div_le_iff₀ (by positivity)]
  apply le_of_sq_le_sq _ (by positivity)
  refine hx.trans ?_
  rw [div_pow,Real.sq_sqrt (by positivity),← Real.rpow_mul_natCast hp.le,
    show (1/4:ℝ)*(↑(2:ℕ):ℝ)=1/2 by norm_num,← Real.sqrt_eq_rpow,
    div_le_div_iff₀ (by positivity) (by positivity)]
  linarith [mul_le_mul_of_nonneg_left hs hc]
#print axioms from_square
end FixedMix

