import PrimeOrbOrdered29

/-!
# Short integral vectors in a common kernel

For a fixed list of output letters d, take vectors annihilating each
reflected first factor at every selected d. Prepending a new vector makes
it possible to use the last nonzero block on either strip of a test.
-/
noncomputable section
namespace PrimeOrb.Flags
open Finset FieldTarget FieldTarget.AxisTables FieldTarget.CylinderTest
open OAI.NumberTheory.Transcendence.Tensor.Diagonal.Crossing
open PrimeOrb.Ordered (Steps earlier tri card_steps twice_tri)
attribute [local instance 2000] instDecidableEqFin
set_option linter.concreteInstances false
set_option maxHeartbeats 1900000
set_option maxRecDepth 7500
variable {w b h m l r : ℕ} {P Q : Type}

theorem costs {K I : Type} [Fintype I] [Fintype K] (W : K → I → ℤ)
    {q C B : ℕ} (hw : 0 < w) (hq : 0 < q) (hc : 0 < C)
    (hi : 0 < Fintype.card I) (count : Fintype.card I ≤ 2^(q*w))
    (bound : ∀ k j, |W k j| ≤ 2^(B*w))
    (room : (C+(q+B))*Fintype.card K ≤ C*Fintype.card I) :
    Box.SmallKernel W (2^(C*w)) := by
  refine Box.kernel W (p := (q+B)*w) (Nat.mul_pos (by omega) hw) hi
    (Nat.mul_pos hc hw) (Nat.le_succ _) ?_ ?_
  · intro k
    refine (sum_le_sum (s := univ) (fun j _ => bound k j)).trans ?_
    rw [sum_const,card_univ,nsmul_eq_mul,add_mul,pow_add]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast count) (by positivity)
  · rw [← add_mul,mul_right_comm (C+(q+B)),mul_right_comm C w]
    exact Nat.mul_le_mul_right _ room

abbrev Form (w : ℕ) := Label w → Label w → ℤ
abbrev Columns (w m : ℕ) := Fin m → Label w → ℤ

structure Frame (A : P → Form w) (d : Fin m → Label w)
    (x : Columns w l) (c : Fin l → Label w) (b : ℕ) : Prop where
  bound : ∀ j a, |x j a| ≤ 2^(b*w)
  pivot : ∀ j, x j (c j) ≠ 0
  zeros : ∀ i j, i < j → x i (c j) = 0
  kill : ∀ j p k, ∑ a, x j a * A p a (d k) = 0

theorem frame [Fintype P] (A : P → Form w) (d : Fin m → Label w)
    (hw : 0 < w) (hb : 0 < b)
    (hA : ∀ p a y, |A p a y| ≤ 2^w)
    (room : (b+2)*(Fintype.card P*m+m) ≤ b*2^w)
    (l : ℕ) (hl : l ≤ m) :
    ∃ (x : Columns w l) (c : Fin l → Label w), Frame A d x c b := by
  induction l with
  | zero =>
    exact ⟨Fin.elim0, Fin.elim0, fun j => j.elim0, fun j => j.elim0,
      fun i => i.elim0, fun j => j.elim0⟩
  | succ l ih =>
    obtain ⟨x,c,hx⟩ := ih (by omega)
    let K := (P × Fin m) ⊕ Fin l
    let W : K → Label w → ℤ := Sum.elim
      (fun a j => A a.1 j (d a.2)) (fun i j => if c i = j then 1 else 0)
    have bound : ∀ k j, |W k j| ≤ 2^(1*w) := by
      rintro (p|i) j
      · simpa only [W,Sum.elim_inl,one_mul] using hA p.1 j (d p.2)
      · change |if c i = j then (1:ℤ) else 0| ≤ _
        split <;> simp only [abs_one,abs_zero]
        · exact one_le_pow₀ (by decide)
        · positivity
    have space : (b+(1+1))*Fintype.card K ≤ b*Fintype.card (Label w) := by
      simp only [K,Label,Fintype.card_sum,Fintype.card_prod,Fintype.card_fin]
      exact (Nat.mul_le_mul_left _ (Nat.add_le_add_left
        (show l ≤ m by omega) _)).trans room
    obtain ⟨f,hf,ker,a,ne⟩ := costs W (q := 1) (B := 1) hw one_pos hb
      (by simp [Label]) (by simp [Label]) bound space
    have hzero (i : Fin l) : f (c i) = 0 := by
      have h := ker (Sum.inr i)
      simpa [W,mul_ite] using h
    let X : Columns w (l+1) := Fin.cases f x
    let C : Fin (l+1) → Label w := Fin.cases a c
    refine ⟨X,C,?_,?_,?_,?_⟩
    · intro j u
      cases j using Fin.cases with
      | zero => simpa only [X,Fin.cases_zero,Nat.cast_pow,Nat.cast_ofNat] using hf u
      | succ j => exact hx.bound j u
    · intro j
      cases j using Fin.cases with
      | zero => exact ne
      | succ j => exact hx.pivot j
    · intro i j hij
      cases j using Fin.cases with
      | zero => exact (Fin.not_lt_zero _ hij).elim
      | succ j =>
        cases i using Fin.cases with
        | zero => exact hzero j
        | succ i => exact hx.zeros i j (Fin.succ_lt_succ_iff.mp hij)
    · intro j p k
      cases j using Fin.cases with
      | zero => exact ker (Sum.inl (p,k))
      | succ j => exact hx.kill j p k

end PrimeOrb.Flags
end
#print axioms PrimeOrb.Flags.costs
#print axioms PrimeOrb.Flags.frame
