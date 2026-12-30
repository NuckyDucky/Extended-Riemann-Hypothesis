import Oriented23
/-! Finite encoding for the mirror test. Condition on the whole input,
then encode only the remaining ambiguity in the permuted output.
Based on the signal order in OpenAI math Reflection/Mirror/Spec. -/
namespace HiddenRange
open scoped Classical

variable {E X Y : Type} [Finite Y] (x : E → X) (y : E → Y)

def fiber (a : X) : Set Y := {b | ∃ e, x e = a ∧ y e = b}

/-- A single code alphabet suffices for all inputs. -/
theorem ranked [Finite X] [Nonempty X] :
    ∃ a : X, ∃ z : E → fiber x y a, ∀ e f, x e = x f → (z e = z f ↔ y e = y f) := by
  classical
  let _ : ∀ a, Fintype (fiber x y a) := fun _ => Fintype.ofFinite _
  obtain ⟨a,h⟩ := Finite.exists_max fun b => Fintype.card (fiber x y b)
  let emb := fun b => (Function.Embedding.nonempty_of_card_le (h b)).some
  let f := fun (b : X) (t : Y) (ht : t ∈ fiber x y b) => emb b ⟨t,ht⟩
  refine ⟨a,fun e => f (x e) (y e) ⟨e,rfl,rfl⟩,?_⟩
  intro e g he
  dsimp only
  generalize_proofs p q
  revert p q
  rw [he]
  intro p q
  exact (emb _).injective.eq_iff.trans (by simp)

/-- A permutation preserves the sum. One coordinate can always be
recovered if the input and all other coordinates are available. -/
theorem drop_one {R : Type} [AddCommGroup R] {n : ℕ}
    (u v : Fin n → R) (a b : Equiv.Perm (Fin n)) (j : Fin n)
    (same : u = v) (eq : ∀ l, l ≠ j → u (a l) = v (b l)) :
    u ∘ a = v ∘ b := by
  have t : ∑ l, u (a l) = ∑ l, v (b l) := by
    rw [Equiv.sum_comp a u,Equiv.sum_comp b v,same]
  let T := Finset.univ.erase j
  have h : ∑ l ∈ T, u (a l) = ∑ l ∈ T, v (b l) :=
    Finset.sum_congr rfl (fun l hl => eq l (Finset.mem_erase.mp hl).1)
  rw [← Finset.sum_erase_add _ _ (Finset.mem_univ j),
    ← Finset.sum_erase_add Finset.univ (fun l => v (b l)) (Finset.mem_univ j),h] at t
  funext l
  by_cases hl : l = j
  · subst l; exact add_left_cancel t
  exact eq l hl

/-- Common two-valued alphabet, even under independently chosen
controls. This allows different signs at different coordinates. -/
theorem binary {R : Type} {n : ℕ} (f : Bool → R) (σ : E → Fin n → Bool)
    (π : E → Equiv.Perm (Fin n)) (a : X) :
    Nat.card (fiber x (fun e j => f (σ e (π e j))) a) ≤ 2^n := by
  let w := fun t : Fin n → Bool => f ∘ t
  have sub : fiber x (fun e j => f (σ e (π e j))) a ⊆ Set.range w := by
    rintro z ⟨e,_,rfl⟩
    exact ⟨σ e ∘ π e,rfl⟩
  exact (Nat.card_mono (Set.finite_range _) sub).trans
    ((Nat.card_le_card_of_surjective (Set.rangeFactorization w) Set.rangeFactorization_surjective).trans (by simp [Nat.card_eq_fintype_card]))

#print axioms ranked
#print axioms drop_one
#print axioms binary
end HiddenRange
