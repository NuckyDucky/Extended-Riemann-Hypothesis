import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic

/-! Weighted triangular selection and the aggregate directed graph bound. -/
noncomputable section
namespace PrimeOrb.PrivateResidue
open Finset
open scoped Classical
variable {I J : Type} [Fintype I] [Fintype J]

/-- The closed in-neighborhood includes the vertex itself exactly once.
An allowed pair is one at which the entry vanishes in the quotient. -/
def degree (Z : I → I → Prop) (x : I) : ℕ :=
  (univ.filter fun y => ¬(y ≠ x ∧ Z y x)).card

theorem degree_pos (Z : I → I → Prop) (x : I) : 0 < degree Z x :=
  card_pos.mpr ⟨x,by simp⟩

def arcs (Z : I → I → Prop) : ℕ := ∑ x, (degree Z x - 1)

theorem arcs_eq (Z : I → I → Prop) :
    arcs Z = ∑ x, (univ.filter fun y => y ≠ x ∧ ¬Z y x).card := by
  refine sum_congr rfl fun x _ => ?_
  let S := univ.filter fun y => y ≠ x ∧ ¬Z y x
  have e : (univ.filter fun y => ¬(y ≠ x ∧ Z y x)) = insert x S := by
    ext y
    by_cases h : y = x <;> simp [S,h]
  rw [degree,e,card_insert_of_notMem (by simp [S]),Nat.add_sub_cancel]

private theorem step (Z : I → I → Prop) (w : I → ℝ) (hw : ∀ i, 0 ≤ w i)
    (S : Finset I) (hne : S.Nonempty) :
    ∃ i ∈ S, (∑ j ∈ S.filter (fun j => ¬(i ≠ j ∧ Z i j)), w j / degree Z j) ≤ w i := by
  apply exists_le_of_sum_le hne
  simp_rw [sum_filter]
  rw [sum_comm]
  refine sum_le_sum fun j _ => ?_
  calc
    _ ≤ ∑ i, if ¬(i ≠ j ∧ Z i j) then w j / degree Z j else 0 := by
      apply sum_le_sum_of_subset_of_nonneg (subset_univ S)
      intro i _ _
      split
      · exact div_nonneg (hw j) (by positivity)
      · exact le_rfl
    _ = w j := by
      rw [← sum_filter,sum_const,nsmul_eq_mul]
      exact mul_div_cancel₀ _ (by exact_mod_cast (degree_pos Z j).ne')

/-- Deterministic version of retaining a vertex earlier than its neighbors
in a random order. There is no need to choose an order in advance. -/
theorem triangle (Z : I → I → Prop) (w : I → ℝ) (hw : ∀ i, 0 ≤ w i)
    (S : Finset I) :
    ∃ (n : ℕ) (f : Fin n → I), (∀ i, f i ∈ S) ∧
      (∀ i j, i < j → Z (f i) (f j)) ∧
      (∑ i ∈ S, w i / degree Z i) ≤ ∑ i, w (f i) := by
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    rcases S.eq_empty_or_nonempty with hS|hS
    · subst S
      exact ⟨0,Fin.elim0,by simp⟩
    obtain ⟨i,hi,cap⟩ := step Z w hw S hS
    let P := fun j => i ≠ j ∧ Z i j
    have sub : S.filter P ⊂ S := filter_ssubset.mpr ⟨i,hi,by simp [P]⟩
    obtain ⟨n,f,hf,ht,hwf⟩ := ih _ sub
    let F : Fin (n+1) → I := Fin.cons i f
    refine ⟨n+1,F,?_,?_,?_⟩
    · intro x
      cases x using Fin.cases with
      | zero => exact hi
      | succ x => simpa [F] using (mem_filter.mp (hf x)).1
    · intro x y lt
      cases y using Fin.cases with
      | zero => exact (Fin.not_lt_zero x lt).elim
      | succ y =>
        cases x using Fin.cases with
        | zero => simpa [F] using (mem_filter.mp (hf y)).2.2
        | succ x => simpa [F] using ht x y (Fin.succ_lt_succ_iff.mp lt)
    · rw [← sum_filter_add_sum_filter_not S P,Fin.sum_univ_succ]
      simp only [F,Fin.cons_zero,Fin.cons_succ]
      exact (add_le_add hwf cap).trans_eq (add_comm _ _)

private theorem point (a u p d : ℝ) (ha : 0 ≤ a) (hu : a ≤ u) (hd : 1 ≤ d) :
    (2*p-p^2)*a ≤ a/d + p^2 * (u * (d-1)) := by
  have dpos : 0 < d := by linarith
  have left : (2*p-p^2)*a - p^2 * (a*(d-1)) ≤ a/d := by
    apply (le_div_iff₀ dpos).mpr
    nlinarith only [mul_nonneg ha (sq_nonneg (1-p*d))]
  have right := mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right hu (sub_nonneg.mpr hd)) (sq_nonneg p)
  linarith

private theorem total (Z : I → I → Prop) (w : I → ℝ) (u K : ℝ)
    (hw : ∀ i, 0 ≤ w i) (hu : ∀ i, w i ≤ u)
    (cap : ∀ (n : ℕ) (f : Fin n → I), (∀ i j, i < j → Z (f i) (f j)) →
      (∑ i, w (f i)) ≤ K) (p : ℝ) :
    (2*p-p^2)*(∑ i, w i) ≤ K + p^2 * (u * arcs Z) := by
  obtain ⟨n,f,_,hf,ha⟩ := triangle Z w hw univ
  have bound := ha.trans (cap n f hf)
  have eq : (arcs Z : ℝ) = ∑ i, ((degree Z i : ℝ)-1) := by
    unfold arcs
    rw [Nat.cast_sum]
    exact sum_congr rfl fun i _ => by rw [Nat.cast_sub (degree_pos Z i), Nat.cast_one]
  rw [eq]
  refine le_trans ?_ (add_le_add_left bound _)
  simp only [mul_sum, ← sum_add_distrib]
  exact sum_le_sum fun i _ => point _ _ _ _ (hw i) (hu i) (by exact_mod_cast degree_pos Z i)

/-- Aggregate all cuts, possibly with different residue moduli.
The threshold is strict. -/
theorem small_diagonal (Z : J → I → I → Prop) (w : J → I → ℝ)
    (u K : J → ℝ) (hu : ∀ j, 0 ≤ u j)
    (hw : ∀ j i, 0 ≤ w j i) (hw' : ∀ j i, w j i ≤ u j)
    (cap : ∀ j (n : ℕ) (f : Fin n → I), (∀ x y, x < y → Z j (f x) (f y)) →
      (∑ x, w j (f x)) ≤ K j)
    (hI : 0 < Fintype.card I)
    (room : (∑ j, K j) * ((Fintype.card I : ℝ) + ∑ j, u j * arcs (Z j)) <
      (Fintype.card I : ℝ)^2) :
    ∃ i, (∑ j, w j i) < 1 := by
  let B : ℝ := Fintype.card I
  let E : ℝ := ∑ j, u j * arcs (Z j)
  let p := B / (B+E)
  have Bp : 0 < B := by unfold B; exact_mod_cast hI
  have Ep : 0 ≤ E := sum_nonneg fun j _ => mul_nonneg (hu j) (by positivity)
  have pos : 0 < B+E := by linarith
  have pe : p*(B+E) = B := div_mul_cancel₀ _ pos.ne'
  have pl : 0 ≤ p := div_nonneg Bp.le pos.le
  have pr : p ≤ 1 := (div_le_one pos).mpr (by linarith)
  have cr : (∑ j, K j) < p*B := by
    apply lt_of_mul_lt_mul_right _ pos.le
    rw [mul_right_comm, pe, ← sq]
    exact room
  by_contra! bad
  have hB : B ≤ ∑ j, ∑ i, w j i := by
    rw [sum_comm]
    simpa [B] using sum_le_sum (s := univ) (fun i _ => bad i)
  have hp : 0 ≤ 2*p-p^2 := by nlinarith
  have hs := sum_le_sum (s := univ) fun j _ =>
    total (Z j) (w j) (u j) (K j) (hw j) (hw' j) (cap j) p
  rw [← mul_sum,sum_add_distrib,← mul_sum] at hs
  have hb := (mul_le_mul_of_nonneg_left hB hp).trans hs
  change (2*p-p^2)*B ≤ (∑ j, K j) + p^2*E at hb
  nlinarith only [hb, cr, congrArg (fun t => p*t) pe]

end PrimeOrb.PrivateResidue
end
#print axioms PrimeOrb.PrivateResidue.triangle
#print axioms PrimeOrb.PrivateResidue.small_diagonal
