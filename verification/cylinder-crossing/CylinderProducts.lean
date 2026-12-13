import CylinderSandwich
import CylinderProjection

/-!
# An exponential lower bound for low-rank opposite faces

Hold one letter fixed and keep the orders 1,2,3 and 4. The other two
faces may be dense, arbitrary signed matrices. The width split can
change with each summand.
-/
noncomputable section
open Finset Filter
open OAI.NumberTheory.Transcendence.Tensor.Diagonal.Crossing
open scoped Classical

namespace FieldTarget.CylinderTest
open AxisTables


variable {w r H : ℕ}

theorem vector_bound {n : ℕ} {f : Label n → ℤ} {B : ℤ} (h : ∀ i, |f i| ≤ B) :
    |∑ i, f i| ≤ 2^n * B := by
  apply (abs_sum_le_sum_abs ..).trans
  simpa [Label] using (sum_le_sum (s := univ) (fun i _ => h i))

theorem sandwich_bound (t : Term w) (a : Label w)
    (h₁ : ∀ i y, |t.t₁ a i y| ≤ 2^H)
    (h₂ : ∀ b i x, |t.t₂ b i x| ≤ 1)
    (h₃ : ∀ k x, |t.t₃ a k x| ≤ 2^H)
    (b : Label w) (y : Label t.v) (k : Label t.u) :
    |sandwich t a b y k| ≤ 2^(w+2*H) := by
  apply le_trans (b := 2^t.u * (2^t.v * (2^H * 1 * 2^H)))
  · refine vector_bound fun i => vector_bound fun x => ?_
    rw [abs_mul,abs_mul]
    exact mul_le_mul (mul_le_mul (h₁ _ _) (h₂ _ _ _) (abs_nonneg _) (by positivity))
      (h₃ _ _) (abs_nonneg _) (by positivity)
  rw [mul_one,← pow_add,← pow_add,← pow_add]
  have := t.width
  exact pow_le_pow_right₀ (by norm_num) (by omega)

theorem annihilate (hw : 0 < w) (t : Fin r → Term w) (a : Label w)
    (h₁ : ∀ j i y, |(t j).t₁ a i y| ≤ 2^H)
    (h₂ : ∀ j b i x, |(t j).t₂ b i x| ≤ 1)
    (h₃ : ∀ j k x, |(t j).t₃ a k x| ≤ 2^H)
    (low : 2 * ∑ j, cost (t j) a ≤ 2^w) :
    ∃ f : Label w → ℤ, (∀ i, |f i| ≤ 2^(6*(w+2*H))) ∧
      (∀ j d, ∑ b, f b * (t j).contract a b a d = 0) ∧ ∃ q, f q ≠ 0 := by
  choose p kill using (fun j => choose_entries (t j) a)
  let K := (j : Fin r) × Fin (cost (t j) a)
  let W (k : K) (b : Label w) := sandwich (t k.1) a b (p k.1 k.2).1 (p k.1 k.2).2
  have card : Fintype.card (Label w) = 2^w := Fintype.card_fin _
  have small : 2 * Fintype.card K ≤ Fintype.card (Label w) := by
    rw [card,Fintype.card_sigma]
    simpa only [Fintype.card_fin] using low
  obtain ⟨f,hf,hz,ne⟩ := kernel (w := w+2*H) (by omega)
    (by rw [card]; apply Nat.pow_le_pow_right (by decide); omega)
    W (fun k b => sandwich_bound _ _ (h₁ k.1) (h₂ k.1) (h₃ k.1) b _ _) small
  exact ⟨f,hf,fun j => kill j f (fun z => hz ⟨j,z⟩),ne⟩

theorem products (hw : 0 < w) (t : Fin r → Term w) (ht : ∀ j, Binary (t j))
    (a : Label w) (low : 2 * ∑ j, cost (t j) a ≤ 2^w) : Separates 6 t := by
  obtain ⟨f,bound,hz,q,ne⟩ := annihilate (H := 0) hw t a
    (fun j i y => by simpa using (ht j).1 a i y)
    (fun j => (ht j).2.1) (fun j k x => by simpa using (ht j).2.2.1 a k x) low
  let G (p : Pair w) : ℤ := if p = (a,a) then 1 else 0
  refine ⟨liftTest G f q,fun x => ?_,fun j => ?_,?_⟩
  · simp only [liftTest,G]
    split_ifs <;> simp_all only [mul_one,mul_zero,add_zero,abs_zero]
    all_goals positivity
  · rw [pairing]
    simpa [measure,G,ite_mul,read] using hz j q
  · rw [pairing]
    simp [ideal,tr,G,mul_ite,ne]

theorem exponential (hw : 0 < w) (t : Fin r → Term w) (ht : ∀ j, Binary (t j))
    (a : Label w) (R : ℕ) (ranks : ∀ j, cost (t j) a ≤ R)
    (few : 2*r*R ≤ 2^w) : Separates 6 t := by
  apply products hw t ht a
  refine le_trans (Nat.mul_le_mul_left _ (sum_le_sum fun j _ => ranks j)) ?_
  simpa [mul_assoc] using few

end FieldTarget.CylinderTest
end

#print axioms FieldTarget.CylinderTest.sandwich_bound
#print axioms FieldTarget.CylinderTest.annihilate
#print axioms FieldTarget.CylinderTest.products
#print axioms FieldTarget.CylinderTest.exponential
