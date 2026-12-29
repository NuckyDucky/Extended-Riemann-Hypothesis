import OrbSix29

noncomputable section
namespace PrimeOrb.Fold29
open OAI.NumberTheory.Transcendence.Tensor.Diagonal.Crossing
open Finset
open scoped Classical
set_option maxHeartbeats 1400000

private theorem bits_out {I : Type} [Fintype I] (f : I → Fin 2 → Fin 2 → ℤ) :
    (∑ i, ∑ r, ∑ h, f i r h) = ∑ r, ∑ h, ∑ i, f i r h := by
  rw [sum_comm]
  exact sum_congr rfl (fun _ _ => sum_comm)

private theorem front {I K J L : Type} [Fintype I] [Fintype K] [Fintype J] [Fintype L]
    (f : I → K → J → L → Fin 2 → Fin 2 → ℤ) :
    (∑ i, ∑ m, ∑ j, ∑ l, ∑ r, ∑ h, f i m j l r h) =
      ∑ r, ∑ h, ∑ i, ∑ m, ∑ j, ∑ l, f i m j l r h := by
  simp_rw [bits_out (I := L), bits_out (I := J), bits_out (I := K), bits_out (I := I)]

variable {w x y z t d e p q : ℕ} {M : ℤ}

/-- The residual 02 and 13 bits stay free. The two repeated parts of
the 02 label are matched by integer zero masks on faces 1 and 3. -/
theorem fold (F : Six29.Faces w x y z t d e) (hm : 0 ≤ M) (hf : F.Bounded M)
    (pack : ((Label p × Label q) × Fin 2) ≃ Label d) (s : Fin 2 → Label e) :
    ∃ (A : Label w → (Label x × Label p) → (Label t × Label q) → Fin 2 → ℤ)
      (B : Label w → (Label x × Label p) → (Label y × Label p) → Fin 2 → ℤ)
      (C : Label w → (Label z × Label q) → (Label y × Label p) → Fin 2 → ℤ)
      (D : Label w → (Label z × Label q) → (Label t × Label q) → Fin 2 → ℤ),
      (∀ a i l r, |A a i l r| ≤ M) ∧ (∀ b i j h, |B b i j h| ≤ M) ∧
      (∀ c m j r, |C c m j r| ≤ M) ∧ (∀ g m l h, |D g m l h| ≤ M) ∧
      ∀ a b c g, (∑ r, ∑ h : Fin 2, F.slice r (s h) a b c g) =
        ∑ i, ∑ m, ∑ j, ∑ l, ∑ r : Fin 2, ∑ h : Fin 2,
          A a i l r * B b i j h * C c m j r * D g m l h := by
  let A := fun (a : Label w) (i : Label x × Label p) (l : Label t × Label q) (r : Fin 2) =>
    F.f₀ a i.1 l.1 (pack ((i.2,l.2),r))
  let B := fun (b : Label w) (i : Label x × Label p) (j : Label y × Label p) (h : Fin 2) =>
    if j.2 = i.2 then F.f₁ b i.1 j.1 (s h) else 0
  let C := fun (c : Label w) (m : Label z × Label q) (j : Label y × Label p) (r : Fin 2) =>
    F.f₂ c m.1 j.1 (pack ((j.2,m.2),r))
  let D := fun (g : Label w) (m : Label z × Label q) (l : Label t × Label q) (h : Fin 2) =>
    if l.2 = m.2 then F.f₃ g m.1 l.1 (s h) else 0
  refine ⟨A,B,C,D,fun _ _ _ _ => hf.1 _ _ _ _,?_,fun _ _ _ _ => hf.2.2.1 _ _ _ _,?_,?_⟩
  · intro b i j h
    unfold B
    split
    · exact hf.2.1 _ _ _ _
    · simpa only [abs_zero] using hm
  · intro g m l h
    unfold D
    split
    · exact hf.2.2.2 _ _ _ _
    · simpa only [abs_zero] using hm
  intro a b c g
  rw [← pack.sum_comp (fun r => ∑ h : Fin 2, F.slice r (s h) a b c g),
    Fintype.sum_prod_type_right]
  symm
  rw [front]
  apply sum_congr rfl
  intro r _
  symm
  rw [sum_comm]
  symm
  apply sum_congr rfl
  intro h _
  symm
  rw [Fintype.sum_prod_type]
  symm
  rw [Six29.reorder]
  unfold Six29.Faces.slice
  refine sum_congr rfl (fun u _ => sum_congr rfl (fun v _ =>
    sum_congr rfl (fun i _ => sum_congr rfl (fun m _ => ?_))))
  rw [Fintype.sum_prod_type_right, sum_eq_single u]
  · apply sum_congr rfl
    intro j _
    rw [Fintype.sum_prod_type_right, sum_eq_single v]
    · simp [A,B,C,D]
    · intro v' _ hv
      simp [D,hv]
    · simp
  · intro u' _ hu
    simp [B,hu]
  · simp

#print axioms fold
end PrimeOrb.Fold29
end
