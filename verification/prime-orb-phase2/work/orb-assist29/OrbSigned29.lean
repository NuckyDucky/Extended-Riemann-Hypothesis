import PrimeOrbRawRank29
import OrbPencil29

namespace PrimeOrb.Assist.Signed
open PrimeOrb.RawWitness

/-- Left-associated matrix multiplication visits the loop in the order t,j,s,i.
The raw table reads i,j,s,t instead. -/
private theorem reorder (f : Fin 2 → Fin 2 → Fin 2 → Fin 2 → ℂ) :
    (∑ t, ∑ j, ∑ s, ∑ i, f i j s t) = ∑ i, ∑ j, ∑ s, ∑ t, f i j s t := by
  rw [Finset.sum_comm]
  symm
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.sum_comm]
  symm
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun s _ => Finset.sum_comm

/-- At width (1,1), exact integer readings would give the forbidden complex
trace pairing. The first and third faces reverse their internal indices. -/
theorem no_square (A B C D : Table 1 1 1)
    (h : ∀ q, read (k := 1) ⟨1, 1, A, B, C, D⟩ q = target q) : False := by
  apply Pencil.impossible
    (fun a => Matrix.of fun t i => (A a i t : ℂ))
    (fun b => Matrix.of fun i s => (B b i s : ℂ))
    (fun c => Matrix.of fun s j => (C c j s : ℂ))
    (fun d => Matrix.of fun j t => (D d j t : ℂ))
  intro a b c d
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.of_apply,
    Finset.sum_mul]
  rw [reorder (fun i j s t =>
    (A a i t : ℂ) * B b i s * C c j s * D d j t)]
  have hc := congrArg (fun z : ℤ => (z : ℂ)) (h ((a,b),(c,d)))
  simp only [PrimeOrb.RawWitness.read, PrimeOrb.RawWitness.target,
    Int.cast_sum, Int.cast_mul, apply_ite (fun z : ℤ => (z : ℂ)),
    Int.cast_one, Int.cast_zero] at hc
  exact hc

/-- No sign or magnitude restriction on any table entry. -/
theorem signed_width (t : Raw 1) (h : ∀ q, read t q = target q) :
    3 ≤ t.u + t.v := by
  obtain ⟨hu, hv⟩ := exact_widths t h
  by_contra hlt
  obtain ⟨u, v, A, B, C, D⟩ := t
  change 1 ≤ u at hu
  change 1 ≤ v at hv
  change ¬ 3 ≤ u + v at hlt
  have eu : u = 1 := by omega
  have ev : v = 1 := by omega
  subst u
  subst v
  exact no_square A B C D h

#print axioms no_square
#print axioms signed_width
end PrimeOrb.Assist.Signed
