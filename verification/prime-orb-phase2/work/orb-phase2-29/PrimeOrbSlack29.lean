import PrimeOrbLinear29

/-!
# Exponentially many columns away from saturation

The exceptional terms may each use the entire width. All remaining terms
are charged for the product of their two internal alphabet sizes.
-/
noncomputable section
namespace PrimeOrb.Rectangle
open Finset Filter FieldTarget FieldTarget.AxisTables FieldTarget.CylinderTest
open OAI.NumberTheory.Transcendence.Tensor.Diagonal.Crossing
open scoped Classical
set_option maxHeartbeats 1300000
variable {w r s B D : ℕ}

def size (t : Term w) : ℕ := 2^(t.u+t.v)

theorem peak (hs : s ≤ 2*w) (t : Term w) : load t s ≤ 2^w * size t := by
  unfold size load
  rw [← pow_add]
  by_cases h : 2*t.v+(2*w-s) ≤ w+(t.u+t.v)
  · exact (min_le_left _ _).trans (Nat.pow_le_pow_right (by decide) h)
  · exact (min_le_right _ _).trans (Nat.pow_le_pow_right (by decide) (by omega))

theorem except (hw : 0 < w) (t : Fin r → Term w)
    (S : Finset (Fin r)) (hs : S.card ≤ w)
    (rest : 24*(∑ j ∈ Sᶜ, size (t j)) ≤ 2^w) :
    ∃ i ≤ w, 24*(∑ j, load (t j) (2*i)) + 16 ≤ 23 * 2^(2*w) := by
  let e : S ≃ Fin S.card := Fintype.equivFinOfCardEq (Fintype.card_coe S)
  obtain ⟨i,hi,h⟩ := even_scale hw (fun j => t (e.symm j).val) hs
  refine ⟨i,hi,?_⟩
  have a : (∑ j ∈ S, load (t j) (2*i)) =
      ∑ j : Fin S.card, load (t (e.symm j).val) (2*i) := by
    exact (sum_attach S (fun j => load (t j) (2*i))).symm.trans (by
      simpa only [attach_eq_univ] using
        (e.symm.sum_comp (fun j : S => load (t j.val) (2*i))).symm)
  have b : 24*(∑ j ∈ Sᶜ, load (t j) (2*i)) ≤ 2^(2*w) := by
    calc
      _ ≤ 24*(∑ j ∈ Sᶜ, 2^w * size (t j)) :=
        Nat.mul_le_mul_left _ (sum_le_sum fun j _ => peak (by omega) _)
      _ = 2^w*(24*∑ j ∈ Sᶜ, size (t j)) := by rw [← mul_sum,mul_left_comm]
      _ ≤ 2^w*2^w := Nat.mul_le_mul_left _ rest
      _ = _ := by rw [← pow_add,two_mul]
  rw [← sum_add_sum_compl S,a]
  omega

theorem with_rest (hw : 0 < w) (t : Fin r → Term w) (ht : ∀ j, Binary (t j))
    (S : Finset (Fin r)) (hs : S.card ≤ w)
    (rest : 24*(∑ j ∈ Sᶜ, size (t j)) ≤ 2^w) : Separates 69 t := by
  obtain ⟨i,hi,room⟩ := except hw t S hs rest
  exact scale_power hw (s := 2*i) (by omega) t ht (by decide) (by omega)

/-- A column outside this set leaves at least floor(w/D)+5 unused bits. -/
def near (D : ℕ) (t : Fin r → Term w) : Finset (Fin r) :=
  univ.filter fun j => w ≤ (t j).u+(t j).v+w/D+4

theorem light_cost (t : Fin r → Term w) (hr : r ≤ 2^(w/D)) :
    24*(∑ j ∈ (near D t)ᶜ, size (t j)) ≤ 2^w := by
  let S := (near D t)ᶜ
  apply le_of_mul_le_mul_left _ (show 0 < (2:ℕ)^(w/D) by positivity)
  have card : S.card ≤ 2^(w/D) := (card_le_univ S).trans (by simpa using hr)
  calc
    _ = ∑ j ∈ S, 2^(w/D) * (24*size (t j)) := by rw [mul_sum,mul_sum]
    _ ≤ ∑ _j ∈ S, (2:ℕ)^w := by
      refine sum_le_sum (fun j hj => ?_)
      have h : ¬ w ≤ (t j).u+(t j).v+w/D+4 := by
        simpa only [S,near,mem_compl,mem_filter,mem_univ,true_and] using hj
      apply le_trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (show 24 ≤ 2^5 by decide)))
      unfold size
      rw [← pow_add,← pow_add]
      exact Nat.pow_le_pow_right (by decide) (by omega)
    _ = S.card * 2^w := by simp
    _ ≤ _ := Nat.mul_le_mul_right _ card

theorem few_near (hw : 0 < w) (t : Fin r → Term w) (hr : r ≤ 2^(w/D))
    (ht : ∀ j, Binary (t j)) (h : (near D t).card ≤ w) : Separates 69 t :=
  with_rest hw t ht _ h (light_cost t hr)

end PrimeOrb.Rectangle
end
#print axioms PrimeOrb.Rectangle.except
#print axioms PrimeOrb.Rectangle.with_rest
#print axioms PrimeOrb.Rectangle.few_near
