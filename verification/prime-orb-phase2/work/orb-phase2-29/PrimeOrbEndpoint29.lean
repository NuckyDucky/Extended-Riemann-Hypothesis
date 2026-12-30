import PrimeOrbWidthBudget29

/-!
# The closed box endpoint for a general signed target

At saturation an integer row with box radius B is B times a sign row.
As soon as B exceeds one, the sign row fits the strict test. This argument
requires neither a parity condition nor a target mass assumption.
-/
noncomputable section
namespace PrimeOrb.Endpoint
open Finset FieldTarget FieldTarget.CylinderTest
open OAI.NumberTheory.Transcendence.Tensor.Diagonal.Patch
set_option maxHeartbeats 1400000
variable {I J : Type} [Fintype I] [Fintype J]

theorem box (Y : I → ℤ) (W : J → I → ℤ) (f : I → ℤ) (b : J → ℝ) (B Q : ℤ)
    (hB : 1 < B) (capacity : (Fintype.card I : ℤ)*B ≤ Q)
    (hY : ∀ i, |Y i| ≤ 1) (hf : ∀ i, |f i| ≤ B)
    (kill : ∀ j, ∑ i, f i * W j i = 0)
    (approx : ∀ i, ∃ z : ℤ, |(Y i : ℝ) - ∑ j, b j * (W j i : ℝ) - Q * (z : ℝ)|
      ≤ (Q : ℝ)⁻¹) : ∑ i, f i * Y i = 0 := by
  cases isEmpty_or_nonempty I with
  | inl h => rw [Fintype.sum_empty]
  | inr h =>
    have cap : (∑ _i : I, B) ≤ Q := by
      rw [sum_const,card_univ,nsmul_eq_mul]
      exact capacity
    have le := sum_le_sum (s := univ) (fun i _ => hf i)
    rcases le.lt_or_eq with lt|eq
    · exact detect Y W f b Q hY (lt.trans_le cap) kill approx
    have sat (i : I) : |f i| = B :=
      (sum_eq_sum_iff_of_le (fun i _ => hf i)).mp eq i (mem_univ _)
    let g (i : I) : ℤ := if 0 ≤ f i then 1 else -1
    have out (i : I) : f i = B*g i := by
      have a := sat i
      unfold g
      split
      next hi => rw [abs_of_nonneg hi] at a; simpa only [mul_one] using a
      next hi => rw [abs_of_neg (lt_of_not_ge hi)] at a; rw [mul_neg_one]; omega
    have rebuild (L : I → ℤ) : (∑ i, f i*L i) = B*∑ i, g i*L i := by
      rw [mul_sum]
      exact sum_congr rfl fun i _ => by rw [out i,mul_assoc]
    have kg (j : J) : ∑ i, g i * W j i = 0 :=
      (mul_eq_zero.mp ((rebuild _).symm.trans (kill j))).resolve_left (by omega)
    have hg : ∑ i, |g i| < Q := by
      refine lt_of_lt_of_le ?_ cap
      refine sum_lt_sum_of_nonempty univ_nonempty fun i _ => ?_
      unfold g
      split <;> simpa using hB
    rw [rebuild Y,detect Y W g b Q hY hg kg approx,mul_zero]

theorem sharp {w C : ℕ} (hw : 0 < w) (hc : 0 < C)
    (f : CylinderTest.Quad w → ℤ) (hf : ∀ x, |f x| ≤ 2^(C*w))
    (W : J → CylinderTest.Quad w → ℤ) (b : J → ℝ)
    (kill : ∀ j, ∑ x, f x * W j x = 0)
    (app : ∀ x, Almost ((C+4)*w) (target x) (∑ j, b j * (W j x : ℝ))) :
    ∑ x, f x * target x = 0 := by
  refine box target W f b (2^(C*w)) (2^((C+4)*w)) ?_ ?_ ?_ hf kill ?_
  · exact one_lt_pow₀ (by decide) (Nat.mul_pos hc hw).ne'
  · rw [card_quad]
    push_cast
    rw [← pow_add,add_mul,add_comm]
  · intro i
    unfold target
    split <;> norm_num
  · intro i
    obtain ⟨_,⟨z,rfl⟩,hz⟩ := app i
    refine ⟨z,?_⟩
    rw [Below,zpow_neg,zpow_natCast] at hz
    push_cast at hz ⊢
    exact hz

end PrimeOrb.Endpoint
end

#print axioms PrimeOrb.Endpoint.box
#print axioms PrimeOrb.Endpoint.sharp
