import LibrarianHelixObtuse29
import LibrarianHelixShadow29
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

noncomputable section
namespace FieldTarget.CylinderThesis.Ellipse.Corners.Census.Faults29
open Finset Module Submodule
open scoped InnerProductSpace
variable {A J : Type} [Fintype A] [Fintype J] [DecidableEq J]

def row (S : Finset J) : EuclideanSpace ℝ J :=
  WithLp.toLp 2 (fun j => if j ∈ S then (1:ℝ) else 0)

theorem row_inner (S T : Finset J) :
    ⟪row S,row T⟫_ℝ = ((S ∩ T).card : ℝ) := by
  rw [PiLp.inner_apply]
  calc
    _ = ∑ j : J, if j ∈ S ∩ T then (1:ℝ) else 0 := by
      apply sum_congr rfl
      intro j _
      rw [Real.inner_apply]
      change (if j ∈ S then (1:ℝ) else 0) * (if j ∈ T then (1:ℝ) else 0) = _
      by_cases hs : j ∈ S <;> by_cases ht : j ∈ T <;> simp [hs,ht]
    _ = _ := by
      rw [sum_boole]
      have he : univ.filter (fun j => j ∈ S ∩ T) = S ∩ T := by ext j; simp
      rw [he]

def centered (S : Finset J) : EuclideanSpace ℝ J :=
  (Fintype.card J : ℝ) • row S - (S.card : ℝ) • row univ

theorem centered_mem (S : Finset J) :
    centered S ∈ (ℝ ∙ row (univ : Finset J))ᗮ := by
  apply mem_orthogonal_singleton_iff_inner_left.mpr
  simp only [centered,inner_sub_left,real_inner_smul_left,row_inner,inter_univ,card_univ]
  ring

theorem centered_inner (S T : Finset J) :
    ⟪centered S,centered T⟫_ℝ =
      (Fintype.card J : ℝ) * (Fintype.card J * ((S ∩ T).card : ℝ) - S.card * (T.card : ℝ)) := by
  simp only [centered,inner_sub_left,inner_sub_right,real_inner_smul_left,
    real_inner_smul_right,row_inner,inter_univ,univ_inter,card_univ]
  ring

theorem center_nonpos (S T : Finset J) {q : ℕ} (hm : Fintype.card J ≤ 4*q)
    (hs : q ≤ (S \ T).card) (ht : q ≤ (T \ S).card) :
    ⟪centered S,centered T⟫_ℝ ≤ 0 := by
  rw [centered_inner]
  apply mul_nonpos_of_nonneg_of_nonpos (by positivity)
  have aux (a b : ℕ) (hab : a ≤ b) (h : (S ∩ T).card + q ≤ a) :
      (Fintype.card J : ℝ) * (S ∩ T).card ≤ (a:ℝ)*b := by
    have h₁ : (Fintype.card J : ℝ) + 4*((S ∩ T).card : ℝ) ≤ 4*a := by
      exact_mod_cast (show Fintype.card J + 4*(S ∩ T).card ≤ 4*a by omega)
    have h₂ : (a:ℝ) ≤ b := by exact_mod_cast hab
    nlinarith [mul_le_mul_of_nonneg_left h₁ (Nat.cast_nonneg (α:=ℝ) (Fintype.card J)),
      sq_nonneg ((Fintype.card J : ℝ) - 2*a),
      mul_le_mul_of_nonneg_left h₂ (Nat.cast_nonneg (α:=ℝ) a)]
  apply sub_nonpos.mpr
  rcases le_total S.card T.card with h|h
  · exact aux _ _ h (by have := card_sdiff_add_card_inter S T; omega)
  · rw [mul_comm (S.card : ℝ)]
    have he := card_sdiff_add_card_inter T S
    rw [inter_comm] at he
    exact aux _ _ h (by omega)

theorem binary_bound {G : A → Finset J} {q : ℕ}
    (hq : 0 < q) (hm : Fintype.card J ≤ 4*q)
    (h : ∀ i j, i ≠ j → q ≤ (G i \ G j).card) (ha : 1 < Fintype.card A) :
    Fintype.card A ≤ 2 * (Fintype.card J - 1) := by
  classical
  haveI : Nontrivial A := Fintype.one_lt_card_iff_nontrivial.mp ha
  have sizes (i : A) : 0 < (G i).card ∧ (G i).card < Fintype.card J := by
    obtain ⟨j,hj⟩ := exists_ne i
    have h₁ := (h i j hj.symm).trans (card_le_card (sdiff_subset : G i \ G j ⊆ G i))
    have h₂ := h j i hj
    have h₃ := card_sdiff_add_card (G j) (G i)
    have h₄ := (G j ∪ G i).card_le_univ
    omega
  obtain ⟨a⟩ := (inferInstance : Nonempty A)
  have hj : 0 < Fintype.card J := lt_trans (sizes a).1 (sizes a).2
  let K := (ℝ ∙ row (univ : Finset J))ᗮ
  have hr : row (univ : Finset J) ≠ 0 := by
    apply real_inner_self_pos.mp
    rw [row_inner,inter_self,card_univ]
    exact_mod_cast hj
  have hd : finrank ℝ K = Fintype.card J - 1 := by
    have he := (ℝ ∙ row (univ : Finset J)).finrank_add_finrank_orthogonal
    rw [finrank_span_singleton hr,finrank_euclideanSpace] at he
    unfold K
    omega
  let u : A → K := fun i => ⟨centered (G i),centered_mem _⟩
  have nz (i : A) (_ : i ∈ univ) : u i ≠ 0 := by
    apply real_inner_self_pos.mp
    change 0 < ⟪centered (G i),centered (G i)⟫_ℝ
    rw [centered_inner,inter_self,← sub_mul]
    exact mul_pos (by exact_mod_cast hj)
      (mul_pos (sub_pos.mpr (by exact_mod_cast (sizes i).2)) (by exact_mod_cast (sizes i).1))
  have hh := (obtuse _ K hd univ u nz
    (fun i _ j _ hij => center_nonpos _ _ hm (h i j hij) (h j i hij.symm))).1
  rwa [card_univ] at hh

theorem quarter_bound {d m q : ℕ} (hq : 0 < q) (hm : 3 ≤ m) (hu : m ≤ 4*q)
    {p : Fin m → Fin d → ℕ} (h : Visible 6 q p) : d ≤ 2*m-2 := by
  apply reduce_clean h
  intro B I _ _ _ hi G hg
  rw [Fintype.card_fin] at hi ⊢
  by_cases hb : 1 < Fintype.card B
  · have hle := binary_bound hq (hi.trans hu) hg hb
    omega
  · omega

theorem error_upper {ps : List ℕ} (hi : independent ps)
    {p : Fin 12 → Fin ps.length → ℕ} (h : Corrects ps 6 1 0 p) : ps.length ≤ 22 :=
  quarter_bound (q:=3) (by decide) (by decide) (by decide)
    (necessary hi (by decide) (corrects_iff.mp h))

#print axioms row_inner
#print axioms centered_mem
#print axioms centered_inner
#print axioms center_nonpos
#print axioms binary_bound
#print axioms quarter_bound
#print axioms error_upper
end FieldTarget.CylinderThesis.Ellipse.Corners.Census.Faults29
