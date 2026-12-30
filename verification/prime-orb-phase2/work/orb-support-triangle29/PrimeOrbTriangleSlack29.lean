import PrimeOrbTriangle29
import PrimeOrbSlack29

/-!
# One additional unrestricted column amid many columns with slack

We use the same total cost for the remaining columns as Rectangle.with_rest.
-/
noncomputable section
namespace PrimeOrb.Triangle
open Finset FieldTarget FieldTarget.CylinderTest FieldTarget.AxisTables
open OAI.NumberTheory.Transcendence.Tensor.Diagonal.Crossing
open Rectangle
open scoped Classical
set_option maxHeartbeats 1500000
variable {w r D : ℕ}

theorem with_light (hw : 3 ≤ w) (t : Fin r → Term w) (ht : ∀ j, Binary (t j))
    (S : Finset (Fin r)) (hs : S.card ≤ w+1)
    (rest : 24*(∑ j ∈ Sᶜ, size (t j)) ≤ 2^w) : Separates 69 t := by
  by_cases small : S.card ≤ w
  · exact Rectangle.with_rest (by omega) t ht S small rest
  let e : S ≃ Fin (w+1) := Fintype.equivFinOfCardEq ((Fintype.card_coe S).trans (by omega))
  have sub (F : Fin r → ℕ) : (∑ j ∈ S, F j) = ∑ j, F (e.symm j).val := by
    exact (sum_attach S F).symm.trans (by
      simpa only [attach_eq_univ] using
        (e.symm.sum_comp (fun j : S => F j.val)).symm)
  have light (F : Fin r → ℕ) (le : ∀ j, F j ≤ 2^w * size (t j)) :
      24*(∑ j ∈ Sᶜ, F j) ≤ 2^(2*w) := by
    calc
      _ ≤ 24*(∑ j ∈ Sᶜ, 2^w * size (t j)) :=
        Nat.mul_le_mul_left _ (sum_le_sum fun j _ => le j)
      _ = 2^w*(24*∑ j ∈ Sᶜ, size (t j)) := by rw [← mul_sum,mul_left_comm]
      _ ≤ 2^w*2^w := Nat.mul_le_mul_left _ rest
      _ = _ := by rw [← pow_add,two_mul]
  rcases dichotomy (w := w) (by omega) (fun j => t (e.symm j).val)
      with ⟨i,hi,h⟩ | ⟨⟨a,ha⟩,h⟩
  · apply scale_power (by omega) (s := 2*i) (by omega) t ht (by decide)
    have b := light (fun j => load (t j) (2*i)) (fun _ => peak (by omega) _)
    rw [← sum_add_sum_compl S,sub]
    omega
  · let p := (e.symm a).val
    have hv : (t p).v = w := ha
    have width := (t p).width
    apply triangular (by omega) (by decide) t ht p (by omega)
    have b := light (fun j => 4^(t j).v) (fun j => by
      rw [show (4:ℕ) = 2^2 by decide, ← pow_mul, size, ← pow_add]
      have := (t j).width
      exact Nat.pow_le_pow_right (by decide) (by omega))
    have c := other_card t p
    rw [hv,← sum_add_sum_compl S,sub] at c
    have d := lower_card w
    have pow : (2:ℕ)^(2*w) = 4^w := by rw [pow_mul]; rfl
    have m : 8 * 2^w ≤ (2:ℕ)^(2*w) := by
      rw [show (8:ℕ) = 2^3 by decide,← pow_add]
      exact Nat.pow_le_pow_right (by decide) (by omega)
    omega

theorem few_heavy (hw : 3 ≤ w) (t : Fin r → Term w) (hr : r ≤ 2^(w/D))
    (ht : ∀ j, Binary (t j)) (h : (near D t).card ≤ w+1) : Separates 69 t :=
  with_light hw t ht _ h (light_cost t hr)

end PrimeOrb.Triangle
end
#print axioms PrimeOrb.Triangle.with_light
#print axioms PrimeOrb.Triangle.few_heavy
