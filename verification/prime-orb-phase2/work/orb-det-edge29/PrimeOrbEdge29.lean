import PrimeOrbFifths29

/-! # Three entries to the left of the gap between 2 and 3

Reverse the orientation and choose either the full rectangle or three
sixty-fourths of it. Charge the right side at the existing rate 672/480.
The left side needs just its cardinality and its three possible widths.
-/
noncomputable section
namespace PrimeOrb.Sides
open Finset Ordered FieldTarget FieldTarget.AxisTables FieldTarget.CylinderTest
open OAI.NumberTheory.Transcendence.Tensor.Diagonal.Crossing
attribute [local instance 2000] instDecidableEqFin
set_option linter.concreteInstances false
set_option maxHeartbeats 1400000
set_option maxRecDepth 6500

variable {w r : ℕ}

def edgeCost (w m z : ℕ) := min (4^(w-z)) (tri m * 4^z)

private def weight (z : ℕ) : ℕ := if z=0 then 8 else if z=1 then 4 else 1

private theorem three (z : Fin r → ℕ) (S : Finset (Fin r)) (sz : S.card=3)
    (lo : ∀ j ∈ S, z j ≤ 2) :
    (∑ j ∈ S, (4:ℕ)^z j) ≤ 18 ∨ (∑ j ∈ S, weight (z j)) ≤ 13 := by
  obtain ⟨x,y,u,xy,xu,yu,rfl⟩ := card_eq_three.mp sz
  have a := lo x (by simp)
  have b := lo y (by simp)
  have c := lo u (by simp)
  simp [xy,xu,yu]
  interval_cases z x <;> interval_cases z y <;> interval_cases z u <;> decide

private theorem full (hw : 13 ≤ w) (j : ℕ) (hj : j ≤ 2) :
    16*edgeCost w (2^w) j ≤ weight j * ((2:ℕ)^w * 2^w) + 8*2^w := by
  have h (i : ℕ) (hi : i ≤ w) : 4^i * 4^(w-i) = (2:ℕ)^w * 2^w := by
    rw [← pow_add,Nat.add_sub_of_le hi,show 4=2^2 by decide,← pow_mul, two_mul,pow_add]
  unfold edgeCost
  interval_cases j
  · have h₀ := twice_tri (2^w)
    have h₁ := min_le_right ((4:ℕ)^(w-0)) (tri (2^w)*4^0)
    change 16*_ ≤ 8*_+_
    linarith only [h₀,h₁]
  · have h₁ := min_le_left ((4:ℕ)^(w-1)) (tri (2^w)*4^1)
    change 16*_ ≤ 4*_+_
    linarith only [h₁,h 1 (by omega),Nat.zero_le (2^w)]
  · have h₁ := min_le_left ((4:ℕ)^(w-2)) (tri (2^w)*4^2)
    change 16*_ ≤ 1*_+_
    linarith only [h₁,h 2 (by omega),Nat.zero_le (2^w)]

private theorem short_arith (a l b : ℕ) (ha : 128 ≤ a)
    (hl : l ≤ tri (3*a)*18) (hb : 320*b ≤ 7*((64*a)*(64*a))) :
    (33+3)*(l+b) ≤ 33*((64*a)*(3*a)) := by
  linarith only [hl,hb,twice_tri (3*a),Nat.mul_le_mul_right a ha,Nat.zero_le a]

private theorem full_arith (n l b : ℕ) (hn : 8192 ≤ n)
    (hl : 16*l ≤ 13*(n*n)+3*(8*n)) (hb : 320*b ≤ 7*(n*n)) :
    (33+3)*(l+b) ≤ 33*(n*n) := by
  linarith only [hl,hb,Nat.mul_le_mul_right n hn,Nat.zero_le n]

/-- The middle entry need not subsidize the comparison. -/
theorem edge_plan (hw : 13 ≤ w) (z : Fin r → ℕ) (hz : ∀ j, z j ≤ w)
    (S : Finset (Fin r)) (sz : S.card=3) (p : Split z S 2 5) :
    ∃ m : ℕ, 0 < m ∧ m ≤ 2^w ∧
      (33+3)*(∑ j, edgeCost w m (z j)) ≤ 33*(2^w*m) := by
  have right (m : ℕ) : 320*(∑ j ∈ Sᶜ, edgeCost w m (z j)) ≤ 7*((2:ℕ)^w*2^w) := by
    have h := right_cost p (by omega : 5 ≤ w) (by omega) hz
    change 480*(∑ j ∈ Sᶜ, (4:ℕ)^(w-z j)) ≤ 672*4^(w-3) at h
    have eq : (2:ℕ)^w*2^w = 64*4^(w-3) := by
      rw [← pow_add,← two_mul,pow_mul,show 2^2=4 by decide,show 64=4^3 by decide,
        ← pow_add,Nat.add_sub_of_le (by omega : 3 ≤ w)]
    have h₁ : (∑ j ∈ Sᶜ, edgeCost w m (z j)) ≤ ∑ j ∈ Sᶜ, (4:ℕ)^(w-z j) :=
      sum_le_sum fun _ _ => min_le_left _ _
    rw [eq]
    omega
  rcases three z S sz p.low with small|large
  · let a := 2^(w-6)
    have ha : 128 ≤ a :=
      Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 7 ≤ w-6)
    have eq : (2:ℕ)^w = 64*a := by
      unfold a
      rw [show 64=2^6 by decide,← pow_add,Nat.add_sub_of_le (by omega : 6 ≤ w)]
    have hl : (∑ j ∈ S, edgeCost w (3*a) (z j)) ≤ tri (3*a)*18 := by
      apply le_trans _ (Nat.mul_le_mul_left _ small)
      rw [mul_sum]
      exact sum_le_sum fun _ _ => min_le_right _ _
    have hb := right (3*a)
    refine ⟨3*a,by omega,by omega,?_⟩
    rw [← sum_add_sum_compl S,eq]
    rw [eq] at hb
    exact short_arith _ _ _ ha hl hb
  · have hn : 8192 ≤ (2:ℕ)^w := Nat.pow_le_pow_right (by decide : 0 < 2) hw
    have hl := sum_le_sum (s := S) (fun j hj => full hw (z j) (p.low j hj))
    rw [← mul_sum,sum_add_distrib,← sum_mul,sum_const,sz,smul_eq_mul] at hl
    refine ⟨2^w,by positivity,le_rfl,?_⟩
    rw [← sum_add_sum_compl S]
    exact full_arith _ _ _ hn (hl.trans (Nat.add_le_add_right (Nat.mul_le_mul_right _ large) _))
      (right _)

theorem edge (hw : 13 ≤ w) (t : Fin (w+2) → Term w) (ht : ∀ j, Binary (t j))
    (z : Fin (w+2+1) → ℕ) (hz : ∀ j, z j ≤ w)
    (_hz0 : 2*z 0 ≤ w+1 ∧ w ≤ 2*z 0+1)
    (hv : ∀ j, (t j).v ≤ z j.succ) (hu : ∀ j, (t j).u+z j.succ ≤ w)
    (S : Finset (Fin (w+2+1))) (sz : S.card=3) (p : Split z S 2 5) : Separates 33 t := by
  obtain ⟨m,hm,mw,room⟩ := edge_plan hw z hz S sz p
  apply Rectangle.reverse_cut t
  apply Ordered.binary (by omega) mw hm _ (fun j => CylinderShop.flip_binary (ht j)) (by decide)
  have h (j : Fin (w+2)) : rows (CylinderShop.flip (t j)) m ≤ edgeCost w m (z j.succ) := by
    change min (2^(2*(t j).u)) (tri m * 2^(2*(t j).v)) ≤ _
    unfold edgeCost
    simp only [show 4=2^2 by decide,← pow_mul]
    have := hu j
    have := hv j
    exact min_le_min (Nat.pow_le_pow_right (by decide) (by omega))
      (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) (by omega)))
  rw [Fin.sum_univ_succ] at room
  have := sum_le_sum (s := univ) (fun j _ => h j)
  omega

end PrimeOrb.Sides
end
#print axioms PrimeOrb.Sides.edge_plan
#print axioms PrimeOrb.Sides.edge
