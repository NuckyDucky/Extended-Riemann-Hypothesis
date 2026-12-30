import PrimeOrbTriangleSlack29
import Mathlib.LinearAlgebra.Matrix.Rank

/-!
# A residual dimension bound for the four-site test

Select actual columns forming a basis modulo the span of the light columns.
Only these representatives and the light columns are given to the integer
mask construction. No rational basis coefficient is used to scale the mask.
-/
noncomputable section
namespace PrimeOrb.Triangle
open Finset FieldTarget FieldTarget.CylinderTest FieldTarget.AxisTables
open OAI.NumberTheory.Transcendence.Tensor.Diagonal.Crossing
open Rectangle
open scoped Classical
set_option maxHeartbeats 1500000
variable {w r D C : ℕ}

def col (t : Fin r → Term w) (j : Fin r) (x : Quad w) : ℚ :=
  (CylinderTest.read (t j) x : ℚ)

def lightSpace (t : Fin r → Term w) (L : Finset (Fin r)) :=
  Submodule.span ℚ (Set.range (fun j : L => col t j.val))

def residual (t : Fin r → Term w) (L : Finset (Fin r)) :=
  Module.finrank ℚ (Submodule.span ℚ (Set.range ((lightSpace t L).mkQ ∘ col t)))

private theorem orthogonal {J : Type} (v : J → Quad w → ℚ) (f : Quad w → ℤ)
    (zero : ∀ j, ∑ x, (f x : ℚ) * v j x = 0)
    (y : Quad w → ℚ) (hy : y ∈ Submodule.span ℚ (Set.range v)) :
    ∑ x, (f x : ℚ) * y x = 0 := by
  induction hy using Submodule.span_induction with
  | mem a ha => obtain ⟨j,rfl⟩ := ha; exact zero j
  | zero => simp
  | add a b _ _ ih jh => simp [mul_add,sum_add_distrib,ih,jh]
  | smul z a _ ih =>
    simp only [Pi.smul_apply,smul_eq_mul]
    simp_rw [mul_left_comm (↑(f _)) z]
    rw [← mul_sum,ih,mul_zero]

theorem restore {J : Type} (t : Fin r → Term w) (L : Finset (Fin r))
    (a : J → Fin r) (f : Quad w → ℤ)
    (span : Submodule.span ℚ (Set.range (((lightSpace t L).mkQ ∘ col t) ∘ a)) =
      Submodule.span ℚ (Set.range ((lightSpace t L).mkQ ∘ col t)))
    (selected : ∀ j, ∑ x, f x * read (t (a j)) x = 0)
    (light : ∀ j : L, ∑ x, f x * read (t j.val) x = 0)
    (i : Fin r) : ∑ x, f x * read (t i) x = 0 := by
  let P := lightSpace t L
  have h : P.mkQ (col t i) ∈ (Submodule.span ℚ (Set.range (col t ∘ a))).map P.mkQ := by
    rw [Submodule.map_span,← Set.range_comp]
    change _ ∈ Submodule.span ℚ (Set.range (((lightSpace t L).mkQ ∘ col t) ∘ a))
    rw [span]
    exact Submodule.subset_span ⟨i,rfl⟩
  obtain ⟨y,hy,he⟩ := h
  have hy' : col t i - y ∈ P := by
    rw [← P.ker_mkQ,LinearMap.mem_ker,map_sub,he,sub_self]
  have q := orthogonal (col t ∘ a) f (fun j => by
    simp only [Function.comp_apply,col]
    exact_mod_cast selected j) y hy
  have z := orthogonal (fun j : L => col t j.val) f (fun j => by
    simp only [col]
    exact_mod_cast light j) _ hy'
  simp only [Pi.sub_apply,mul_sub,sum_sub_distrib,q,sub_zero,col] at z
  exact_mod_cast z

/-- The cost is paid once for each chosen light index. There is no bound
on the total number of heavy indices. -/
theorem mod_light (hw : 3 ≤ w) (t : Fin r → Term w) (ht : ∀ j, Binary (t j))
    (L : Finset (Fin r)) (rest : 24*(∑ j ∈ L, size (t j)) ≤ 2^w)
    (small : residual t L ≤ w+1) : Separates 69 t := by
  let v := (lightSpace t L).mkQ ∘ col t
  obtain ⟨J,a,inj,span,li⟩ := exists_linearIndependent' ℚ v
  let := Fintype.ofInjective a inj
  have bound : Fintype.card J ≤ w+1 := by
    rw [← finrank_span_eq_card li,span]
    exact small
  let e := Fintype.equivFin (J ⊕ ↥L)
  let index := Sum.elim a (fun j : L => j.val)
  let T := fun i => t (index (e.symm i))
  let A := fun j : J => e (.inl j)
  let B := fun j : L => e (.inr j)
  let S := univ.image A
  have sc : S.card ≤ w+1 := card_image_le.trans (by simpa using bound)
  have comp : Sᶜ = univ.image B := by
    ext i
    obtain ⟨j,rfl⟩ := e.surjective i
    cases j <;> simp [S,A,B,e.injective.eq_iff]
  have bc : 24*(∑ j ∈ Sᶜ, size (T j)) ≤ 2^w := by
    have bi : Function.Injective B := fun _ _ h => Sum.inr.inj (e.injective h)
    rw [comp, sum_image bi.injOn]
    have eq := sum_attach L (fun j => size (t j))
    rw [attach_eq_univ] at eq
    simp only [T,B,e.symm_apply_apply,index,Sum.elim_inr]
    rw [eq]
    exact rest
  obtain ⟨f,hf,kill,ne⟩ := with_light hw T (fun _ => ht _) S sc bc
  refine ⟨f,hf,restore t L a f span (fun j => ?_) (fun j => ?_),ne⟩
  · simpa only [T,A,e.symm_apply_apply,index,Sum.elim_inl] using kill (A j)
  · simpa only [T,B,e.symm_apply_apply,index,Sum.elim_inr] using kill (B j)

theorem heavy_dimension (hw : 3 ≤ w) (t : Fin r → Term w) (ht : ∀ j, Binary (t j))
    (hr : r ≤ 2^(w/D)) (bad : ¬ Separates 69 t) :
    w+2 ≤ residual t (near D t)ᶜ := by
  by_contra! h
  exact bad (mod_light hw t ht _ (light_cost t hr) (by omega))

/-- Only lists with at least w+2 independent classes after removing the
light span can still be required by the test. -/
theorem tests_iff (hw : 3 ≤ w) (hc : 69 ≤ C) :
    Tests C D w ↔ ∀ r (t : Fin r → Term w), r ≤ 2^(w/D) →
      (∀ j, Binary (t j)) → w+2 ≤ residual t (near D t)ᶜ → Separates C t := by
  refine ⟨fun h r t hr ht _ => h r t hr ht,fun h r t hr ht => ?_⟩
  by_cases b : Separates 69 t
  · obtain ⟨f,hf,kill,ne⟩ := b
    exact ⟨f,fun x => (hf x).trans (pow_le_pow_right₀ (by decide)
      (Nat.mul_le_mul_right _ hc)),kill,ne⟩
  · exact h r t hr ht (heavy_dimension hw t ht hr b)

end PrimeOrb.Triangle
end
#print axioms PrimeOrb.Triangle.restore
#print axioms PrimeOrb.Triangle.mod_light
#print axioms PrimeOrb.Triangle.heavy_dimension

#print axioms PrimeOrb.Triangle.tests_iff

