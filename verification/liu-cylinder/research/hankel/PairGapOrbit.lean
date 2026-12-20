import PairGapNodes
import PairGapSeries

/-! The two signs of the square root and their conjugates. Doubling with
conjugates takes real parts of the moments without a reindexing assumption. -/
noncomputable section
namespace FieldTarget.CylinderThesis.PairGap
open NewtonReview.SquareTest NewtonReview.SquareTest.SpectralReview
open PrimeRotation Complex Filter Topology ArtinPrimitiveRootsConjecture
open scoped ComplexConjugate

abbrev Four (ι : Type*) := (ι ⊕ ι) ⊕ (ι ⊕ ι)

def bundle {ι : Type*} (f g : ι → ℂ) : Four ι → ℂ :=
  Sum.elim (Sum.elim f g) (fun i => conj (Sum.elim f g i))

theorem bundle_sum {ι : Type*} {f g : ι → ℂ} {u v : ℂ}
    (hf : HasSum f u) (hg : HasSum g v) :
    HasSum (bundle f g) ((u+v)+conj (u+v)) := by
  have h : HasSum (Sum.elim f g) (u+v) := HasSum.sum hf hg
  exact HasSum.sum h (Complex.hasSum_conj'.mpr h)

variable (K : Type) [Field K] [NumberField K]
abbrev Index := Four (Copies K)
def point (i : Copies K) := lift (q K i)
def site := bundle (point K) (fun i => -point K i)
def coord := bundle (q K) (q K)
def mass (u : Index K) := W (coord K u) / 4

theorem site_sq (u : Index K) : site K u ^ 2 = (1-9*coord K u/4)/64 := by
  rcases u with (i|i)|(i|i) <;> simp [site,bundle,point,coord,lift_sq,← map_pow,map_ofNat]

theorem site_bound (u : Index K) : ‖site K u‖ ≤ 1/8 := by
  rcases u with (i|i)|(i|i) <;> simpa [site,bundle,point] using (in_disk K i).le

theorem W_conj (x : ℂ) : W (conj x) = conj (W x) := by simp [W,map_ofNat]

def raw (k l : ℕ) (i : Copies K) := W (q K i) / 4 * point K i ^ k * q K i ^ l

theorem raw_sum (k l : ℕ) : Summable (raw K k l) := by
  apply (weighted_sum K).of_norm_bounded
  intro i
  have hp : ‖point K i‖ ≤ 1 := (in_disk K i).le.trans (by norm_num)
  have hq : ‖q K i‖ ≤ 1 := (disk_facts K i).1.trans (by norm_num)
  rw [raw,norm_mul,norm_mul,norm_pow,norm_pow,norm_div]
  apply (mul_le_of_le_one_right (by positivity)
    (pow_le_one₀ (norm_nonneg _) hq)).trans
  apply (mul_le_of_le_one_right (by positivity)
    (pow_le_one₀ (norm_nonneg _) hp)).trans
  exact div_le_self (norm_nonneg _) (by norm_num)

def termAt (k l : ℕ) (u : Index K) := mass K u * site K u ^ k * coord K u ^ l

theorem term_zero (l : ℕ) :
    termAt K 0 l = bundle (raw K 0 l) (raw K 0 l) := by
  funext u
  rcases u with (i|i)|(i|i) <;>
    simp [termAt,raw,bundle,mass,coord,W_conj,map_ofNat]

theorem term_one (l : ℕ) :
    termAt K 1 l = bundle (raw K 1 l) (fun i => -raw K 1 l i) := by
  funext u
  rcases u with (i|i)|(i|i) <;>
    simp [termAt,raw,bundle,mass,site,coord,W_conj,map_ofNat]

theorem zero_sum (l : ℕ) :
    HasSum (termAt K 0 l) (difference K l : ℂ) := by
  let f := raw K 0 l
  let v := ∑' i, f i
  have hf : HasSum f v := (raw_sum K 0 l).hasSum
  have hr : v.re * 4 = difference K l := by
    refine HasSum.unique ?_ (moment_value K l)
    refine ((Complex.hasSum_re hf).mul_right 4).congr_fun fun i => ?_
    simp only [f,raw,pow_zero,mul_one]
    rw [div_mul_eq_mul_div]
    norm_num [div_eq_mul_inv,mul_re,mul_im]
    ring
  rw [term_zero,← hr,show ((v.re*4:ℝ):ℂ) = v+v+conj (v+v) by
    apply Complex.ext <;> simp
    ring]
  exact bundle_sum hf hf

theorem one_sum (l : ℕ) : HasSum (termAt K 1 l) 0 := by
  rw [term_one]
  have hf := (raw_sum K 1 l).hasSum
  simpa using bundle_sum hf hf.neg

theorem ladder_sum (k l : ℕ) :
    HasSum (termAt K k l) (ladder (difference K) k l : ℂ) := by
  induction k using Nat.twoStepInduction generalizing l with
  | zero => exact zero_sum K l
  | one => simpa only [ladder,ofReal_zero] using one_sum K l
  | more k ih _ =>
    rw [ladder]
    push_cast
    refine (((ih l).sub ((ih (l+1)).mul_left (9/4))).div_const 64).congr_fun fun u => ?_
    simp only [termAt,pow_add,site_sq,pow_one]
    ring

theorem realizes : Realizes (difference K) (mass K) (site K) := by
  intro k
  refine (ladder_sum K k 0).congr_fun fun u => ?_
  rw [termAt,pow_zero,mul_one]

theorem mass_summable : Summable (fun i => ‖mass K i‖) := by
  simpa only [pow_zero,mul_one] using (realizes K 0).summable.norm

theorem site_real_iff :
    (∀ u : Index K, (site K u).im = 0) ↔ DedekindZetaRH K := by
  rw [← support_iff]
  constructor
  · exact fun h i => h (.inl (.inl i))
  · intro h u
    rcases u with (i|i)|(i|i) <;> simp [site,bundle,point,h]

theorem site_mirror (u : Index K) : ∃ v, site K v = conj (site K u) := by
  rcases u with a | a
  · exact ⟨.inr a,rfl⟩
  · exact ⟨.inl a,by simp [site,bundle]⟩

theorem matching_mass (u v : Index K) (he : site K v = conj (site K u)) :
    mass K v = conj (mass K u) := by
  have h : coord K v = conj (coord K u) := by
    rw [lift_coord (site_sq K v),lift_coord (site_sq K u),he]
    simp [map_ofNat]
  rw [mass,mass,h,W_conj]
  simp [map_ofNat]

theorem site_nonzero (u : Index K) (hu : site K u ≠ 0) : mass K u ≠ 0 := by
  have h : ∀ i : Copies K, point K i ≠ 0 → W (q K i) ≠ 0 := nonzero_node K
  rcases u with (i|i)|(i|i) <;>
    simp [site,mass,coord,bundle,W_conj] at hu ⊢ <;> exact h i hu

theorem real_data (hs : ∀ u, (site K u).im = 0) :
    (∀ u, (mass K u).im = 0) ∧ (∀ u, 0 ≤ (mass K u).re) ∧
    (∃ i j, 0 < (mass K i).re ∧ 0 < (mass K j).re ∧ (site K i).re ≠ (site K j).re) := by
  have h := (site_real_iff K).mp hs
  have hm (u : Index K) : (mass K u).im = 0 ∧ 0 ≤ (mass K u).re := by
    rcases u with (i|i)|(i|i) <;>
      obtain ⟨hi,hr⟩ := W_real K h i <;>
      norm_num [mass,coord,bundle,W_conj,div_eq_mul_inv,mul_im,mul_re,hi] <;>
      positivity
  have hp (u : Index K) (hu : site K u ≠ 0) : 0 < (mass K u).re := by
    exact (hm u).2.lt_of_ne' fun he =>
      site_nonzero K u hu (Complex.ext he (hm u).1)
  obtain ⟨i,hi⟩ := far_node K
  let u : Index K := .inl (.inl i)
  let v : Index K := .inl (.inr i)
  have hu : site K u ≠ 0 := hi
  have hv : site K v = -site K u := rfl
  refine ⟨fun t => (hm t).1,fun t => (hm t).2,u,v,hp u hu,
    hp v (by rw [hv]; exact neg_ne_zero.mpr hu),?_⟩
  rw [hv,neg_re]
  intro he
  exact hu (Complex.ext (by rw [zero_re]; linarith) (hs u))

theorem imag_top :
    ∃ b : ℝ, 0 ≤ b ∧ (∀ u, (site K u).im^2 ≤ b^2) ∧
      ∃ i j, (site K i).im^2 = b^2 ∧ site K j = conj (site K i) ∧ mass K i ≠ 0 := by
  by_cases hr : ∀ i : Copies K, (point K i).im = 0
  · have hs := (site_real_iff K).mpr ((support_iff K).mp hr)
    obtain ⟨i,hi⟩ := far_node K
    let u : Index K := .inl (.inl i)
    obtain ⟨v,hv⟩ := site_mirror K u
    exact ⟨0,le_rfl,by simp [hs],u,v,by rw [hs],hv,site_nonzero K u hi⟩
  push Not at hr
  obtain ⟨i,hi⟩ := hr
  let f (j : Copies K) := (point K j).im^2
  have h0 : 0 < f i := sq_pos_of_ne_zero hi
  have hh (j : Copies K) : f j ≤ ‖q K j‖ := small_im (lift_sq _)
  have he : ∀ᶠ j in cofinite, ‖q K j‖ < f i :=
    (absolute K).tendsto_cofinite_zero.eventually (Iio_mem_nhds h0)
  rw [Filter.eventually_cofinite] at he
  have hf : Set.Finite {j | f i ≤ f j} :=
    he.subset fun j hj => not_lt.mpr (le_trans hj (hh j))
  have hi' : i ∈ hf.toFinset := hf.mem_toFinset.mpr (show f i ≤ f i from le_rfl)
  obtain ⟨k,_,hmax⟩ := hf.toFinset.exists_max_image f ⟨i,hi'⟩
  have hm (j : Copies K) : f j ≤ f k := by
    rcases le_total (f i) (f j) with h|h
    · exact hmax j (hf.mem_toFinset.mpr h)
    · exact h.trans (hmax i hi')
  let u : Index K := .inl (.inl k)
  obtain ⟨v,hv⟩ := site_mirror K u
  have hn : site K u ≠ 0 := by
    intro he
    change point K k = 0 at he
    have hp := h0.trans_le (hm i)
    simp [f,he] at hp
  refine ⟨|(point K k).im|,abs_nonneg _,?_,u,v,(sq_abs _).symm,hv,site_nonzero K u hn⟩
  intro w
  rcases w with (j|j)|(j|j) <;> simpa [site,bundle,f] using hm j

theorem field_data : ∃ b, ArrayData (mass K) (site K) b := by
  obtain ⟨b,hb,hi,hmax⟩ := imag_top K
  exact ⟨b,mass_summable K,site_bound K,hb,hi,hmax,matching_mass K,real_data K⟩

end FieldTarget.CylinderThesis.PairGap
