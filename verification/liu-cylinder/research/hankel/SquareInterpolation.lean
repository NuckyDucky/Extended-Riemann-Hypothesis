import SquarePole

/-! Prescribing real polynomial values on finite sets and at omitted points.
The same interpolation can be used on a sparse family of powers, as long
as the chosen power is injective on the finite set under consideration. -/
noncomputable section
namespace FieldTarget.NewtonReview.SquareTest
open Finset Complex Filter Topology
open scoped ComplexConjugate

theorem interpolate_real (s : Finset ℂ) (f : ℂ → ℂ)
    (hf : ∀ z, f (conj z) = conj (f z)) :
    ∃ (N : ℕ) (p : ℕ → ℝ), ∀ z ∈ s, read N p z = f z := by
  classical
  let T := s ∪ s.image conj
  let P := Lagrange.interpolate T id f
  have he (z : ℂ) (hz : z ∈ T) : P.eval z = f z :=
    Lagrange.eval_interpolate_at_node f (Set.injOn_id _) hz
  refine ⟨P.natDegree+1,fun i => 2*((1/2:ℂ)*P.coeff i).re, fun z hz => ?_⟩
  have h₁ : z ∈ T := mem_union_left _ hz
  have h₂ : conj z ∈ T := mem_union_right _ (mem_image_of_mem _ hz)
  rw [real_coeff,he z h₁,he (conj z) h₂,hf,map_mul,
    starRingEnd_self_apply,show conj (1/2:ℂ) = 1/2 by rw [map_div₀,map_one,map_ofNat]]
  ring

/-- Enforce any finite list of real zeros without affecting the prescribed
measurements on the spectral support. -/
theorem omit_real (s : Finset ℂ) (U : Finset ℝ)
    (hU : ∀ z ∈ s, ∀ u ∈ U, z ≠ (u:ℂ)) (N : ℕ) (p : ℕ → ℝ) :
    ∃ (M : ℕ) (r : ℕ → ℝ), (∀ z ∈ s, read M r z = read N p z) ∧
      (∀ u ∈ U, read M r u = 0) := by
  classical
  let E := U.image (fun u : ℝ => (u:ℂ))
  let f := fun z : ℂ => if z ∈ E then 0 else read N p z
  have symm (z : ℂ) : f (conj z) = conj (f z) := by
    have iff (x : ℂ) (h : x ∈ E) : conj x ∈ E := by
      obtain ⟨u,hu,rfl⟩ := mem_image.mp h
      rw [conj_ofReal]
      exact mem_image_of_mem _ hu
    have eq : conj z ∈ E ↔ z ∈ E :=
      ⟨fun h => by simpa using iff (conj z) h,iff z⟩
    simp only [f,eq,read_conj]
    split <;> simp
  obtain ⟨M,r,hr⟩ := interpolate_real (s ∪ E) f symm
  refine ⟨M,r,fun z hz => ?_,fun u hu => ?_⟩
  · have hz' : z ∉ E := by
      intro h
      obtain ⟨u,hu,rfl⟩ := mem_image.mp h
      exact hU _ hz u hu rfl
    rw [hr z (mem_union_left _ hz)]
    exact ite_eq_right hz'
  · have hu' : (u:ℂ) ∈ E := mem_image_of_mem _ hu
    rw [hr _ (mem_union_right _ hu')]
    exact ite_eq_left hu'

theorem read_pad (n N : ℕ) (p : ℕ → ℝ) (z : ℂ) :
    read (n+N) (pad n p) z = z^n * read N p z := by
  have hf (i : ℕ) (hi : i ∈ range n) : pad n p i = 0 := ite_eq_left (mem_range.mp hi)
  rw [read,sum_range_add, sum_eq_zero (fun i hi => by rw [hf i hi]; simp),
    zero_add,read,Finset.mul_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [show pad n p (n+i) = p i by simp [pad],pow_add]
  ring

def OmitMinors (a : ℝ) (b : ℕ → ℂ) (U : Finset ℝ) : Prop :=
  ∀ (N : ℕ) (p : ℕ → ℝ), (∀ u ∈ U, read N p u = 0) → ∃ m, 0 ≤ minor a b N p m

theorem omit_success {a : ℝ} {b : ℕ → ℂ} {U : Finset ℝ} (h : OmitMinors a b U)
    (N : ℕ) (p : ℕ → ℝ) (hp : ∀ u ∈ U, read N p u = 0) : Success a b N p := by
  intro M
  obtain ⟨m,hm⟩ := h (M+N) (pad M p) (fun u hu => by rw [read_pad,hp u hu,mul_zero])
  exact ⟨m+2*M,by omega,by simpa only [minor,Q,padded,
    show m+1+2*M=m+2*M+1 by omega,show m+2+2*M=m+2*M+2 by omega] using hm⟩

theorem omit_covers {a : ℝ} {b : ℕ → ℂ} {U : Finset ℝ} {F : ℂ → ℂ}
    (h : OmitMinors a b U) (hu : ∀ x, F x = 0 → ∀ u ∈ U, node a x ≠ (u:ℂ)) :
    CoversZeros F a b := by
  intro s hs N p
  have hd : ∀ z ∈ s.image (node a), ∀ u ∈ U, z ≠ (u:ℂ) := by
    intro z hz
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hz
    exact hu x (hs x hx)
  obtain ⟨M,r,he,hr⟩ := omit_real _ U hd N p
  exact ⟨M,r,he,omit_success h M r hr⟩

end FieldTarget.NewtonReview.SquareTest
end
#print axioms FieldTarget.NewtonReview.SquareTest.omit_covers
