import Mathlib

/-! Rounding with two real equality constraints and a linear objective. -/
noncomputable section
open Finset Filter Topology
namespace GrandRH.BoxRounding

variable {ι : Type*}

/-- A direction invisible to the complex reading and supported on the selected indices. -/
theorem direction (A : (ι → ℝ) →ₗ[ℝ] ℂ) (s : Finset ι) (hs : 2 < s.card) :
    ∃ d : ι → ℝ, d ≠ 0 ∧ A d = 0 ∧ ∀ i ∉ s, d i = 0 := by
  classical
  let B : (↥s → ℝ) →ₗ[ℝ] (ι → ℝ) :=
    { toFun := fun v i => if h : i ∈ s then v ⟨i, h⟩ else 0
      map_add' := by
        intro v w
        ext i
        by_cases h : i ∈ s <;> simp [h]
      map_smul' := by
        intro a v
        ext i
        by_cases h : i ∈ s <;> simp [h] }
  have hn : ¬Function.Injective (A.comp B) := by
    intro hi
    have hh := LinearMap.finrank_le_finrank_of_injective hi
    simp [Complex.finrank_real_complex] at hh
    omega
  unfold Function.Injective at hn
  push Not at hn
  obtain ⟨v,w,he,hne⟩ := hn
  refine ⟨B (v - w), ?_, ?_, ?_⟩
  · intro hz
    apply hne
    funext i
    have heq := congrFun hz i.val
    simpa [B, i.property, sub_eq_zero] using heq
  · change (A.comp B) (v - w) = 0
    rw [map_sub, he, sub_self]
  · intro i hi
    simp [B, hi]

variable [Fintype ι]

def fractional (x : ι → ℝ) : Finset ι :=
  univ.filter fun i => 0 < x i ∧ x i < 1

/-- Some nonzero symmetric step remains in the box. -/
theorem step (x d : ι → ℝ) (hx : x ∈ Set.Icc (0 : ι → ℝ) 1)
    (hd : ∀ i ∉ fractional x, d i = 0) :
    ∃ r : ℝ, 0 < r ∧ x + r • d ∈ Set.Icc (0 : ι → ℝ) 1 ∧
      x + (-r) • d ∈ Set.Icc (0 : ι → ℝ) 1 := by
  have he : ∀ᶠ r : ℝ in 𝓝 0, ∀ i, x i + r * d i ∈ Set.Icc (0 : ℝ) 1 := by
    rw [Filter.eventually_all]
    intro i
    by_cases hi : i ∈ fractional x
    · have hc : Continuous (fun r : ℝ => x i + r * d i) := by fun_prop
      have hi' : x i + 0 * d i ∈ Set.Ioo (0 : ℝ) 1 := by
        simpa [fractional] using hi
      exact (hc.continuousAt.eventually (isOpen_Ioo.mem_nhds hi')).mono
        fun _ hh => Set.Ioo_subset_Icc_self hh
    · exact Filter.Eventually.of_forall fun r => by
        simpa [hd i hi] using And.intro (hx.1 i) (hx.2 i)
  obtain ⟨ε,hε,hr⟩ := Metric.eventually_nhds_iff.mp he
  have hb (r : ℝ) (h : |r| < ε) : x + r • d ∈ Set.Icc (0 : ι → ℝ) 1 := by
    have hh := hr (y := r) (by simpa using h)
    exact ⟨fun i => (hh i).1, fun i => (hh i).2⟩
  refine ⟨ε/2, by positivity, hb _ ?_, hb _ ?_⟩
  · rw [abs_of_pos (by positivity : 0 < ε/2)]
    linarith
  · rw [abs_neg, abs_of_pos (by positivity : 0 < ε/2)]
    linarith


/-- An optimal allocation has a representative with at most two fractional coordinates. -/
theorem optimal (A : (ι → ℝ) →ₗ[ℝ] ℂ) (C : (ι → ℝ) →ₗ[ℝ] ℝ)
    (w : ι → ℝ) (hw : w ∈ Set.Icc (0 : ι → ℝ) 1) :
    ∃ x ∈ Set.Icc (0 : ι → ℝ) 1, A x = A w ∧ (fractional x).card ≤ 2 ∧
      ∀ y ∈ Set.Icc (0 : ι → ℝ) 1, A y = A w → C x ≤ C y := by
  let S := Set.Icc (0 : ι → ℝ) 1 ∩ {x | A x = A w}
  have hS : IsCompact S := isCompact_Icc.inter_right
    (isClosed_eq A.continuous_of_finiteDimensional continuous_const)
  obtain ⟨p,hp,hmin⟩ := hS.exists_isMinOn ⟨w,hw,rfl⟩ C.continuous_of_finiteDimensional.continuousOn
  let T := S ∩ {x | C x = C p}
  have hT : IsCompact T := hS.inter_right
    (isClosed_eq C.continuous_of_finiteDimensional continuous_const)
  let f := fun x : ι → ℝ => ∑ i, x i ^ 2
  have hf : Continuous f := by unfold f; fun_prop
  obtain ⟨x,hx,hmax⟩ := hT.exists_isMaxOn ⟨p,hp,rfl⟩ hf.continuousOn
  have hAx : A x = A w := hx.1.2
  have hCx : C x = C p := hx.2
  refine ⟨x,hx.1.1,hAx,?_,fun y hy he => hCx.le.trans (hmin (show y ∈ S from ⟨hy,he⟩))⟩
  by_contra! h
  obtain ⟨d,hd,had,hs⟩ := direction A (fractional x) h
  obtain ⟨r,hr,hu,hv⟩ := step x d hx.1.1 hs
  have huS : x + r • d ∈ S := ⟨hu, by simp [had,hAx]⟩
  have hvS : x + (-r) • d ∈ S := ⟨hv, by simp [had,hAx]⟩
  have hsum : C (x + r • d) + C (x + (-r) • d) = C p + C p := by
    simp only [map_add, map_smul, smul_eq_mul,hCx]
    ring
  have hum : C p ≤ C (x + r • d) := hmin huS
  have hvm : C p ≤ C (x + (-r) • d) := hmin hvS
  have huf : f (x + r • d) ≤ f x := hmax (show x + r • d ∈ T from ⟨huS,by
    change C _ = C p
    linarith⟩)
  have hvf : f (x + (-r) • d) ≤ f x := hmax (show x + (-r) • d ∈ T from ⟨hvS,by
    change C _ = C p
    linarith⟩)
  have hn : ∃ i, d i ≠ 0 := by
    by_contra! hh
    exact hd (funext hh)
  obtain ⟨i,hi⟩ := hn
  have hill : f x + f x < f (x + r • d) + f (x + (-r) • d) := by
    unfold f
    rw [← sum_add_distrib, ← sum_add_distrib]
    apply sum_lt_sum
    · intro j _
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      nlinarith [sq_nonneg (r * d j)]
    · refine ⟨i,mem_univ _,?_⟩
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      nlinarith [sq_pos_of_ne_zero (mul_ne_zero hr.ne' hi)]
  exact (not_lt_of_ge (add_le_add huf hvf)) hill


/-- Delete the fractional entries of an optimal representative. A bound on the
reading of each individual item bounds the resulting complex error. -/
theorem roundDown [DecidableEq ι] (A : (ι → ℝ) →ₗ[ℝ] ℂ)
    (C : (ι → ℝ) →ₗ[ℝ] ℝ) (hc : Monotone C)
    (w : ι → ℝ) (hw : w ∈ Set.Icc (0 : ι → ℝ) 1)
    (δ : ℝ) (hδ : 0 ≤ δ) (ha : ∀ i, ‖A (Pi.single i 1)‖ ≤ δ) :
    ∃ y : ι → ℝ, (∀ i, y i = 0 ∨ y i = 1) ∧ C y ≤ C w ∧ ‖A w - A y‖ ≤ 2 * δ := by
  obtain ⟨x,hx,he,hsize,hmin⟩ := optimal A C w hw
  let y : ι → ℝ := fun i => if x i = 1 then 1 else 0
  have hy : y ≤ x := by
    intro i
    by_cases hi : x i = 1
    · simp [y,hi]
    · simpa [y,hi] using hx.1 i
  refine ⟨y,fun i => by unfold y; split <;> simp, (hc hy).trans (hmin w hw rfl),?_⟩
  have hxy : x - y = ∑ i ∈ fractional x, (x i) • (Pi.single i 1 : ι → ℝ) := by
    ext j
    have hl : 0 ≤ x j := hx.1 j
    have hu : x j ≤ 1 := hx.2 j
    by_cases hj : j ∈ fractional x
    · have hh := (mem_filter.mp hj).2.2.ne
      rw [Finset.sum_apply, Finset.sum_eq_single_of_mem j hj]
      · simp [y,hh]
      · intro i _ hne
        simp [Pi.single_eq_of_ne hne.symm]
    · rw [Finset.sum_apply, Finset.sum_eq_zero]
      · have hz : x j = 0 ∨ x j = 1 := by
          simp [fractional] at hj
          by_cases h : 0 < x j
          · exact Or.inr (le_antisymm hu (hj h))
          · exact Or.inl (le_antisymm (le_of_not_gt h) hl)
        rcases hz with hz | hz <;> simp [y,hz]
      · intro i hi
        have hne : j ≠ i := fun h => hj (h.symm ▸ hi)
        simp [Pi.single_eq_of_ne hne]
  rw [← he, ← map_sub, hxy, map_sum]
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ _i ∈ fractional x, δ := by
      apply sum_le_sum
      intro i _
      rw [map_smul, norm_smul, Real.norm_eq_abs, abs_of_nonneg (show 0 ≤ x i from hx.1 i)]
      exact (mul_le_of_le_one_left (norm_nonneg _) (show x i ≤ 1 from hx.2 i)).trans (ha i)
    _ = ((fractional x).card : ℝ) * δ := by simp
    _ ≤ 2 * δ := mul_le_mul_of_nonneg_right (by exact_mod_cast hsize) hδ

#print axioms direction
#print axioms step
#print axioms optimal
#print axioms roundDown
end GrandRH.BoxRounding
