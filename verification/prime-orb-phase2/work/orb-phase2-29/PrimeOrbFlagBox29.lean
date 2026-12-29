import PrimeOrbStrips29

/-!
# The second integer box

The first family of equations uses the entire test. The next two use the
same triangular schedule, one per strip. The last family imposes the m²
zeros where the strips meet.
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


structure Good (A B : P → Form w) (U : Q → Form w) (d c : Fin m → Label w)
    (x : Columns w m) (z : Data w m) (h : ℕ) : Prop where
  bound : ∀ v, |z v| ≤ 2^(h*w)
  active : ∃ v, z v ≠ 0
  kill : ∀ i, ∑ p, mask d x z p * U i p.1 p.2 = 0
  ordY : ∀ j k, j ≤ k → ∀ i, ∑ a, Y z j a * A i a (d k) = 0
  ordG : ∀ j k, j ≤ k → ∀ i, ∑ a, G z j a * B i a (c k) = 0
  cross : ∀ j k, G z j (d k) = 0

abbrev Eqs (P Q : Type) (m : ℕ) :=
  Q ⊕ ((Steps m × P) ⊕ ((Steps m × P) ⊕ (Fin m × Fin m)))

theorem eqs [Fintype P] [Fintype Q] :
    Fintype.card (Eqs P Q m) = Fintype.card Q + Fintype.card P*m*(m+1)+m*m := by
  simp only [Eqs,Fintype.card_sum,Fintype.card_prod,Fintype.card_fin,card_steps]
  rw [mul_assoc (Fintype.card P),← twice_tri]
  ring

theorem slots : Fintype.card (Var w m) = 2*2^w*m := by
  simp only [Var,Label,Fintype.card_sum,Fintype.card_prod,Fintype.card_fin]
  ring

theorem make [Fintype P] [Fintype Q] (A B : P → Form w) (U : Q → Form w)
    (d c : Fin m → Label w) (x : Columns w m)
    (hw : 0 < w) (hm : 0 < m) (hn : m ≤ 2^w) (hh : 0 < h)
    (hA : ∀ i a u, |A i a u| ≤ 2^w) (hB : ∀ i a u, |B i a u| ≤ 2^w)
    (hU : ∀ i a u, |U i a u| ≤ 2^w) (hx : ∀ j a, |x j a| ≤ 2^(b*w))
    (room : (h+b+5)*(Fintype.card Q+Fintype.card P*m*(m+1)+m*m) ≤ h*(2*2^w*m)) :
    ∃ z, Good A B U d c x z h := by
  let W : Eqs P Q m → Data w m := Sum.elim (fun i => coeff d x (U i))
    (Sum.elim (fun t => firstRow (earlier t.1) (fun a => A t.2 a (d t.1.1)))
      (Sum.elim (fun t => secondRow (earlier t.1) (fun a => B t.2 a (c t.1.1)))
        (fun t => secondRow t.1 (fun a => if a = d t.2 then 1 else 0))))
  have wide : (2:ℤ)^w ≤ 2^((b+2)*w) := pow_le_pow_right₀ (by decide) (by nlinarith)
  have bound : ∀ k v, |W k v| ≤ 2^((b+2)*w) := by
    rintro (i|t|t|t) <;> dsimp only [W,Sum.elim_inl,Sum.elim_inr]
    · exact bound_coeff d x _ hx (hU i)
    · exact bound_first _ (fun a => A t.2 a (d t.1.1)) fun a => (hA _ _ _).trans wide
    · exact bound_second _ (fun a => B t.2 a (c t.1.1)) fun a => (hB _ _ _).trans wide
    · apply bound_second t.1 (fun a => if a = d t.2 then 1 else 0)
      intro a
      split
      · rw [abs_one]
        exact one_le_pow₀ (by decide)
      · rw [abs_zero]
        positivity
  have small : Fintype.card (Var w m) ≤ 2^(3*w) := by
    have h2 : 2 ≤ (2:ℕ)^w := by simpa using (Nat.pow_le_pow_right
      (n := 2) (by decide) (show 1 ≤ w from hw))
    rw [slots,show 3*w = w+w+w by omega,pow_add,pow_add]
    exact Nat.mul_le_mul (Nat.mul_le_mul_right _ h2) hn
  have space : (h+(3+(b+2)))*Fintype.card (Eqs P Q m) ≤ h*Fintype.card (Var w m) := by
    rw [slots,eqs,show h+(3+(b+2)) = h+b+5 by omega]
    exact room
  obtain ⟨z,hz,ker,act⟩ := costs W hw (by decide) hh (by rw [slots]; positivity)
    small bound space
  refine ⟨z,?_,act,?_,?_,?_,?_⟩
  · intro v
    simpa only [Nat.cast_pow,Nat.cast_ofNat] using hz v
  · intro i
    rw [eval]
    exact ker (.inl i)
  · intro j k hj i
    let t : Steps m := ⟨k,⟨j.val,Nat.lt_succ_of_le hj⟩⟩
    rw [← eval_first z j (fun a => A i a (d k))]
    exact ker (.inr (.inl (t,i)))
  · intro j k hj i
    let t : Steps m := ⟨k,⟨j.val,Nat.lt_succ_of_le hj⟩⟩
    rw [← eval_second z j (fun a => B i a (c k))]
    exact ker (.inr (.inr (.inl (t,i))))
  · intro j k
    have eq := ker (.inr (.inr (.inr (j,k))))
    change (∑ v, z v * secondRow j (fun a => if a = d k then 1 else 0) v) = 0 at eq
    rw [eval_second] at eq
    simpa [mul_ite] using eq

end PrimeOrb.Flags
end
#print axioms PrimeOrb.Flags.eqs
#print axioms PrimeOrb.Flags.make
