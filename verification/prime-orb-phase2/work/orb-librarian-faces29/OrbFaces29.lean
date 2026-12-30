import OrbLocal29
import OrbTrace29
import OrbSix29

noncomputable section
namespace PrimeOrb.Faces29
open OAI.NumberTheory.Transcendence.Tensor.Diagonal.Patch
open OAI.NumberTheory.Transcendence.Tensor.Diagonal.Crossing
open PrimeOrb.Web29 PrimeOrb.Local29
open scoped Classical
set_option maxHeartbeats 2400000

variable {w C : ℕ} (P : Polygon 4 w 4)

abbrev Tables := Six29.Faces w (P.web.d e01) (P.web.d e12) (P.web.d e23)
  (P.web.d e03) (P.web.d e02) (P.web.d e13)

def view (i : Fin 4) (a : Label w) (p : Six P.web) : Site P i :=
  readSite P (fun _ => a) (unpackNonloop P.web p) (unpackNonloop P.web p) i

theorem incident (i : Fin 4) (a : Label w) (p q : Six P.web)
    (h : ∀ e : Edge 4, e.src ≠ e.tgt → e.src = i.val ∨ e.tgt = i.val →
      unpack P.web p e = unpack P.web q e) :
    view P i a p = view P i a q := by
  refine Prod.ext rfl (Prod.ext ?_ ?_)
  · funext e he
    exact h e.val e.property (.inl he)
  · funext e he
    exact h e.val e.property (.inr he)

private def fill {n : ℕ} : Label n := ⟨0, Nat.two_pow_pos _⟩

def tables (f : Site P 0 → ℤ) (g : Site P 1 → ℤ)
    (h : Site P 2 → ℤ) (k : Site P 3 → ℤ) : Tables P where
  f₀ a i l r := f (view P 0 a (i,fill,fill,l,r,fill))
  f₁ b i j s := g (view P 1 b (i,j,fill,fill,fill,s))
  f₂ c m j r := h (view P 2 c (fill,j,m,fill,r,fill))
  f₃ d m l s := k (view P 3 d (fill,fill,m,l,fill,s))

theorem table_entry (f : Site P 0 → ℤ) (g : Site P 1 → ℤ)
    (h : Site P 2 → ℤ) (k : Site P 3 → ℤ)
    (a b c d : Label w) (i : Label (P.web.d e01)) (j : Label (P.web.d e12))
    (m : Label (P.web.d e23)) (l : Label (P.web.d e03))
    (r : Label (P.web.d e02)) (s : Label (P.web.d e13)) :
    let p : Six P.web := (i,j,m,l,r,s)
    let F := tables P f g h k
    f (view P 0 a p) * g (view P 1 b p) * h (view P 2 c p) * k (view P 3 d p) =
      F.f₀ a i l r * F.f₁ b i j s * F.f₂ c m j r * F.f₃ d m l s := by
  dsimp only [tables]
  refine congrArg₂ (· * ·) (congrArg₂ (· * ·)
    (congrArg₂ (· * ·) (congrArg f ?_) (congrArg g ?_)) (congrArg h ?_)) (congrArg k ?_)
  all_goals
    apply incident
    intro e hn hi
    rcases classify e with rfl | rfl | rfl | rfl | rfl | rfl | hl
    all_goals first | rfl | exact absurd hi (by decide) | exact (hn hl).elim

abbrev Ordered := Label (P.web.d e02) × Label (P.web.d e13) ×
  Label (P.web.d e01) × Label (P.web.d e23) × Label (P.web.d e12) × Label (P.web.d e03)

def reorder : Ordered P ≃ Six P.web where
  toFun := fun ⟨r,s,i,m,j,l⟩ => (i,j,m,l,r,s)
  invFun := fun ⟨i,j,m,l,r,s⟩ => (r,s,i,m,j,l)
  left_inv := fun _ => rfl
  right_inv := fun _ => rfl

theorem faces (enc : Fin 4 → Label w → Msg w) (hp : P.Small C) :
    ∃ F : Tables P, F.Bounded (2^(2*C*w)) ∧
      ∀ x : Fin 4 → Label w, P.eval (fun i => enc i (x i)) =
        ∑ r, ∑ s, F.slice r s (x 0) (x 1) (x 2) (x 3) := by
  obtain ⟨f,g,h,k,he,hf,hg,hh,hk⟩ := Local29.factors P enc hp
  refine ⟨tables P f g h k, ⟨fun _ _ _ _ => hf _, fun _ _ _ _ => hg _,
    fun _ _ _ _ => hh _, fun _ _ _ _ => hk _⟩, ?_⟩
  intro x
  rw [Trace29.trace, ← Equiv.sum_comp (reorder P) (Trace29.entry P (fun i => enc i (x i)))]
  simp only [Ordered, Fintype.sum_prod_type, Six29.Faces.slice]
  apply Finset.sum_congr rfl
  intro r _
  apply Finset.sum_congr rfl
  intro s _
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro m _
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro l _
  unfold Trace29.entry
  rw [he x]
  exact table_entry P f g h k (x 0) (x 1) (x 2) (x 3) i j m l r s

#print axioms incident
#print axioms table_entry
#print axioms faces
end PrimeOrb.Faces29
end
