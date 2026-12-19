import HelixVisibility

/-! The sharp cutoff for the multiplier, independently of how many grid
readings are allowed. The same lower bound holds on one fixed height. -/
noncomputable section
namespace FieldTarget.CylinderThesis.Ellipse.Corners
open Crossing Finset

theorem product_scale (ps : List ℕ) :
    scale ps (fun _ => 1) = (ps.prod:ℤ) := by
  induction ps with
  | nil => simp [scale]
  | cons p ps ih => rw [scale_cons,ih,List.prod_cons];simp

theorem corner_le {ps : List ℕ} (hi : independent ps) (e : Fin ps.length → ℕ)
    (he : ∀ i, e i ≤ 1) : scale ps e ≤ (ps.prod:ℤ) :=
  (scale_mono hi e (fun _ => 1) he).trans (product_scale ps).le

def completeThrough (ps : List ℕ) (bound : ℤ) : Prop :=
  ∀ x y : ℤ, 0 < x → 0 < y →
    (∀ k, scale ps k ≤ bound → observe ps x k = observe ps y k) →
    ∀ k, observe ps x k = observe ps y k

/-- The zero offset, the axes, and the inferred corner all lie within
the product of the primes. No restriction on the size of the starts. -/
theorem through_product {ps : List ℕ} (hi : independent ps) {x y : ℤ}
    (h : ∀ k, scale ps k ≤ (ps.prod:ℤ) → observe ps x k = observe ps y k) :
    ∀ k, observe ps x k = observe ps y k := by
  have h₀ : pair x = pair y := by
    simpa [observe, scale] using h (fun _ => 0) (corner_le hi _ (fun i => by decide))
  have hm := (same_channels h₀).1
  have hr : rises ps x = rises ps y := by
    funext i
    have hh := h (oneAt i) (corner_le hi _ (fun j => by simp [oneAt];split <;> decide))
    rw [observe,observe,one_step] at hh
    exact congrArg₂ (fun a b : ℤ => a-b) (same_channels hh).1 hm
  have hd : sample ps x = sample ps y := by
    simp only [sample,hm,hr]
    apply (same_channels (h _ (corner_le hi _ ?_))).2
    intro i
    unfold step
    cases chooseStep (infer (mass y) (rises ps y)) i <;> decide
  intro k
  unfold observe
  rw [← forecast hi x k,← forecast hi y k,hm,hr,hd]

theorem all_hidden {ps : List ℕ} (hi : independent ps) {a b : ℤ}
    (ha : free ps a) (hb : free ps b) (hm : mass a = mass b)
    (hd : diff a ≠ diff b) :
    let x := scale ps (fun _ => 2)*a
    let y := scale ps (fun _ => 2)*b
    observe ps x (fun _ => 1) ≠ observe ps y (fun _ => 1) ∧
    ∀ k, observe ps x k ≠ observe ps y k →
      (ps.prod:ℤ) ∣ scale ps k ∧ (ps.prod:ℤ) ≤ scale ps k := by
  have hv := first_visible hi ha hb hm hd (fun _ => 2)
  have hs : step (chooseStep (fun _ : Fin ps.length => 2)) = fun _ => 1 := by
    funext i
    rfl
  dsimp only at hv ⊢
  rw [hs,product_scale] at hv
  exact hv

/-- Both witnesses are positive, have the same mass, and separate for
the first time at the product of all axes. -/
theorem last_pair {ps : List ℕ} (hi : independent ps) :
    ∃ x y : ℤ, 0 < x ∧ 0 < y ∧ mass x = 4*3^ps.length ∧ mass y = 4*3^ps.length ∧
      (∀ k, scale ps k < (ps.prod:ℤ) → observe ps x k = observe ps y k) ∧
      observe ps x (fun _ => 1) ≠ observe ps y (fun _ => 1) := by
  obtain ⟨h₁,a,hp,ha,hda,hma⟩ := fresh hi
  have he := all_hidden hi ha h₁ (hma.trans seed59.2.symm) (by rw [hda,seed59.1];decide)
  let e := fun _ : Fin ps.length => 2
  have hpos := scale_positive hi e
  refine ⟨scale ps e*a,scale ps e*59,mul_pos hpos hp,mul_pos hpos (by decide),?_,?_,?_,he.1⟩
  · rw [(grid hi ha e).2,hma]
    simp [e,mul_comm]
  · rw [(grid hi h₁ e).2,seed59.2]
    simp [e,mul_comm]
  · intro k hk
    exact of_not_not fun hn => (not_le_of_gt hk) (he.2 k hn).2

theorem cutoff_iff {ps : List ℕ} (hi : independent ps) (bound : ℤ) :
    completeThrough ps bound ↔ (ps.prod:ℤ) ≤ bound := by
  constructor
  · intro h
    by_contra! hb
    obtain ⟨x,y,hx,hy,_,_,hs,hd⟩ := last_pair hi
    exact hd (h x y hx hy (fun k hk => hs k (hk.trans_lt hb)) _)
  · intro hb _ _ _ _ h
    exact through_product hi (fun k hk => h k (hk.trans hb))

#print axioms through_product
#print axioms last_pair
#print axioms cutoff_iff
end FieldTarget.CylinderThesis.Ellipse.Corners
