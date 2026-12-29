import PrimeOrbDeterminant29

/-! # A factorial budget for a pivot
The witness construction follows PrimeOrbMinorVisible29.witness_at, retaining
only permutations in the determinant of the smaller adjugate minor. -/
noncomputable section
namespace PrimeOrb.Triangle.Minor
open Finset FieldTarget FieldTarget.CylinderTest FieldTarget.AxisTables
open OAI.NumberTheory.Transcendence.Tensor.Diagonal.Crossing
set_option maxHeartbeats 1700000
variable {w r : ℕ} {X : Type} [Fintype X]

theorem det_factorial {n : ℕ} [DecidableEq (Fin n)] {L : ℤ} (A : Matrix (Fin n) (Fin n) ℤ)
    (h : ∀ i j, |A i j| ≤ L) : |A.det| ≤ (Nat.factorial n : ℤ) * L^n := by
  rw [Matrix.det_apply']
  apply (abs_sum_le_sum_abs ..).trans
  calc
    _ ≤ ∑ _ : Equiv.Perm (Fin n), L^n := by
      apply sum_le_sum
      intro σ _
      simp only [abs_mul,Int.cast_id,Equiv.Perm.sign_abs,one_mul,abs_prod]
      apply le_trans (prod_le_prod₀ (fun _ _ => abs_nonneg _) (fun i _ => h (σ i) i))
      rw [prod_const,card_univ,Fintype.card_fin]
    _ = _ := by rw [sum_const,card_univ,Fintype.card_perm,Fintype.card_fin,nsmul_eq_mul]

theorem cofactor_factorial {J : Type} [Fintype J] [DecidableEq J] {L : ℤ}
    (A : Matrix (Option J) (Option J) ℤ) (i k : Option J)
    (h : ∀ a, a ≠ i → ∀ j, |A a j| ≤ L) :
    |A.cramer (Pi.single i 1) k| ≤ (Nat.factorial (Fintype.card J) : ℤ) * L^(Fintype.card J) := by
  letI : DecidableEq (Fin (Fintype.card J).succ) := instDecidableEqFin _
  letI : DecidableEq (Fin (Fintype.card J)) := instDecidableEqFin _
  let e : Fin (Nat.succ (Fintype.card J)) ≃ Option J :=
    (Fintype.equivFinOfCardEq (Fintype.card_option (α := J))).symm
  rw [Matrix.cramer_eq_adjugate_mulVec,Matrix.mulVec_single_one]
  change |A.adjugate k i| ≤ _
  have eq : @Matrix.adjugate (Fin (Nat.succ (Fintype.card J))) ℤ
      (instDecidableEqFin _) (Fin.fintype _) _ (A.submatrix e e) (e.symm k) (e.symm i) =
      A.adjugate k i := by
    rw [Matrix.adjugate_submatrix_equiv_self,Matrix.submatrix_apply,
      e.apply_symm_apply,e.apply_symm_apply]
  have lap := eq.symm.trans (Matrix.adjugate_fin_succ_eq_det_submatrix (n := Fintype.card J)
    (A.submatrix e e) (e.symm k) (e.symm i))
  rw [lap,abs_mul,abs_pow,abs_neg,
    abs_one,one_pow,one_mul]
  refine @det_factorial (Fintype.card J) (instDecidableEqFin _) L _ (fun a b => ?_)
  simp only [Matrix.submatrix_apply]
  apply h
  intro bad
  exact Fin.succAbove_ne (e.symm i) a (by simpa using congrArg e.symm bad)

theorem witness_factorial {C : ℕ} (Y : X → ℤ) (B : Fin r → X → ℤ)
    (no : (fun x => (Y x : ℚ)) ∉ features B)
    (mass : ∀ i x, |B i x| ≤ 2^(2*w))
    (size : (Nat.factorial r : ℤ) * (2^(2*w))^r ≤ 2^(C*w)) :
    ∃ f : X → ℤ, (∀ x, |f x| ≤ 2^(C*w)) ∧
      (∀ j, (∑ x, f x * B j x) = 0) ∧ (∑ x, f x * Y x) ≠ 0 := by
  classical
  let v : Fin r → X → ℚ := fun i x => (B i x : ℚ)
  obtain ⟨J,a,inj,span,li⟩ := exists_linearIndependent' ℚ v
  let := Fintype.ofInjective a inj
  have card : Fintype.card J = Module.finrank ℚ (features B) := by
    rw [← finrank_span_eq_card li,span]; rfl
  let F : Option J → X → ℤ := fun i x =>
    match i with
    | none => Y x
    | some j => B (a j) x
  have h : LinearIndependent ℚ (fun i x => (F i x : ℚ)) := by
    apply linearIndependent_option.mpr
    refine ⟨li,?_⟩
    change (fun x => (Y x : ℚ)) ∉ Submodule.span ℚ (Set.range (v ∘ a))
    rw [span]
    exact no
  obtain ⟨u,hu,nz⟩ := sample _ h
  let A := Matrix.of fun i k => F i (u k)
  change A.det ≠ 0 at nz
  have cap := (Fintype.card_le_of_injective a inj).trans_eq (Fintype.card_fin r)
  have cost : (Nat.factorial (Fintype.card J) : ℤ) * (2^(2*w))^(Fintype.card J) ≤ 2^(C*w) := by
    apply le_trans _ size
    exact mul_le_mul (by exact_mod_cast Nat.factorial_le cap)
      (pow_le_pow_right₀ (one_le_pow₀ (by decide)) cap) (by positivity) (by positivity)
  have low (i : Option J) (hi : i ≠ none) (k : Option J) : |A i k| ≤ 2^(2*w) := by
    cases i with
    | none => exact False.elim (hi rfl)
    | some j => exact mass (a j) _
  obtain ⟨f,hf,pair⟩ := Rectangle.place (by positivity : 0 ≤ (2:ℤ)^(C*w)) u hu
    (A.cramer (Pi.single none 1)) (fun k => (cofactor_factorial A none k low).trans cost)
  have hit (i : Option J) : (∑ x, f x * F i x) =
      A.det * (Pi.single none 1 : Option J → ℤ) i := by
    rw [pair]
    have g := response A none i 1
    simp only [one_mul] at g
    exact g
  have ortho (y : X → ℚ) (hy : y ∈ Submodule.span ℚ (Set.range (v ∘ a))) :
      ∑ x, (f x : ℚ) * y x = 0 := by
    induction hy using Submodule.span_induction with
    | mem b hb =>
      obtain ⟨j,rfl⟩ := hb
      have g := hit (some j)
      rw [Pi.single_eq_of_ne (by simp),mul_zero] at g
      change (∑ x, f x * B (a j) x) = 0 at g
      change (∑ x, (f x : ℚ) * (B (a j) x : ℚ)) = 0
      exact_mod_cast g
    | zero => simp
    | add a b _ _ ih jh => simp [mul_add,sum_add_distrib,ih,jh]
    | smul z a _ ih =>
      simp only [Pi.smul_apply,smul_eq_mul]
      simp_rw [mul_left_comm (↑(f _)) z]
      rw [← mul_sum,ih,mul_zero]
  refine ⟨f,hf,?_,?_⟩
  · intro j
    have zero := ortho (v j) (by rw [span]; exact Submodule.subset_span ⟨j,rfl⟩)
    unfold v at zero
    exact_mod_cast zero
  · have ne := hit none
    rw [Pi.single_eq_same,mul_one] at ne
    exact ne.trans_ne nz


end PrimeOrb.Triangle.Minor

namespace PrimeOrb.Determinant
open Finset FieldTarget FieldTarget.CylinderTest FieldTarget.AxisTables
open OAI.NumberTheory.Transcendence.Tensor.Diagonal.Crossing
open PrimeOrb.Triangle PrimeOrb.Triangle.Minor
variable {r w C : ℕ}

theorem visible_factorial (t : Fin (r+1) → Term w) (ht : ∀ i, Binary (t i))
    (p : Fin (r+1)) (no : Needed t p)
    (cost : (Nat.factorial r : ℤ) * (2^(2*w))^r ≤ 2^(C*w)) : Visible C t p := by
  obtain ⟨f,bound,kill,hit⟩ := witness_factorial (w := w) (C := C)
    (read (t p)) (fun i => read (t (p.succAbove i))) no
    (fun i => CylinderTest.read_bound _ (ht (p.succAbove i)))
    cost
  refine ⟨f,⟨bound,?_⟩,hit⟩
  intro i ne
  obtain ⟨a,rfl⟩ := Fin.exists_succAbove_eq ne
  exact kill a

theorem fourteen (t : Fin 16 → Term 14) (ht : ∀ i, Binary (t i)) (p : Fin 16) :
    Oriented 33 t p ↔ Needed t p := by
  rw [exact_height (w := 14) (by decide) t ht p (by decide)]
  exact ⟨needed t p,fun h => visible_factorial (r := 15) t ht p h (by decide +kernel)⟩

end PrimeOrb.Determinant
end
#print axioms PrimeOrb.Triangle.Minor.cofactor_factorial
#print axioms PrimeOrb.Triangle.Minor.witness_factorial
#print axioms PrimeOrb.Determinant.visible_factorial
#print axioms PrimeOrb.Determinant.fourteen

