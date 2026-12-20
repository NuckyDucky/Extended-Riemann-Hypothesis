import TurnAffine

/-!
The slope test quantifies over every real horizon after a threshold
and all finite lists at that horizon. No separate boundedness assumption
on compact ranges enters its equivalence with the affine version.
-/
noncomputable section
namespace FieldTarget.CylinderThesis.TurnLists

variable {τ : Type}

def Sublinear (F : Kernel τ) (β : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ T₀ : ℝ, ∀ T : ℝ, T₀ ≤ T → Cap F β T (ε*T)

theorem Cap.restrict {F : Kernel τ} {β S T D : ℝ}
    (h : Cap F β S D) (ht : T ≤ S) : Cap F β T D := by
  intro I _ g s b hh
  exact h _ _ _ _ ⟨hh.1,fun i => ⟨(hh.2.1 i).1,le_trans (hh.2.1 i).2 ht⟩,hh.2.2⟩

theorem sublinear_iff {F : Kernel τ} {β : ℝ} :
    Sublinear F β ↔ ∀ u : ℝ, 0 < u → ∃ A : ℝ, 0 ≤ A ∧ AffineCap F β A u := by
  constructor
  · intro h u hu
    obtain ⟨T₀,hT⟩ := h u hu
    let M := max 1 T₀
    have hM : 1 ≤ M := le_max_left _ _
    have hM' : T₀ ≤ M := le_max_right _ _
    have ha : 0 ≤ u*M := mul_nonneg hu.le (by linarith)
    refine ⟨u*M,ha,?_⟩
    intro T ht
    rcases le_total T M with he|he
    · exact ((hT _ hM').restrict he).mono (le_add_of_nonneg_right
        (mul_nonneg hu.le (by linarith)))
    · exact (hT T (hM'.trans he)).mono (le_add_of_nonneg_left ha)
  · intro h ε he
    obtain ⟨A,_,ha⟩ := h (ε/2) (by positivity)
    refine ⟨max 1 (A/(ε/2)),?_⟩
    intro T ht
    have hT := (le_max_left _ _).trans ht
    have hu := (div_le_iff₀ (half_pos he)).mp ((le_max_right _ _).trans ht)
    exact (ha _ hT).mono (by linarith)

/-- The only asymptotic upper estimate required is for the three-scale
reading itself. No quantitative rate is needed for the centering limit. -/
theorem sublinear_of_turns [Fintype τ] {F : Kernel τ} {β L q : ℝ}
    (hb : 0 < β) (hl : 0 ≤ L) (hq : 0 < q) (hs : q ≤ 3/8)
    (sym : Symmetric F) (bd : Boundary F q L) (gap : Gap (filterPair F L q) β)
    (h : Sublinear (filterPair F L q) β) : Sublinear F β := by
  rw [sublinear_iff] at h ⊢
  intro ε he
  have hn : 0 < 1-q := by linarith
  let G := 4/(1-q)^2
  have hg : 0 < G := by unfold G; positivity
  let u := ε/(G*(1+1*L))
  have hu : 0 < u := by unfold u; positivity
  obtain ⟨A,ha,cap⟩ := h u hu
  have hh := affine hb hl hq hs sym bd gap ha hu.le zero_lt_one cap
  have hid : 4/(1-q)^2*u*(1+1*L) = ε := by
    change G*u*(1+1*L) = ε
    rw [mul_comm G,mul_assoc]
    exact div_mul_cancel₀ _ (by positivity)
  rw [hid] at hh
  refine ⟨_,?_,hh⟩
  positivity

#print axioms sublinear_iff
#print axioms sublinear_of_turns
end FieldTarget.CylinderThesis.TurnLists
