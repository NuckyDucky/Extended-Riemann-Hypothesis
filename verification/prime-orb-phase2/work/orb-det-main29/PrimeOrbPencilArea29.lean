import PrimeOrbPencil29
import PrimeOrbResponse29

/-!
# Cylinder cuts for the quaternion determinant

The two strokes can use different embeddings and different widths. A
failure must have one fixed projective direction across all of them.
-/
noncomputable section
namespace PrimeOrb.Pencil
open Finset FieldTarget FieldTarget.CylinderTest FieldTarget.AxisTables
open OAI.NumberTheory.Transcendence.Tensor.Diagonal.Crossing
open PrimeOrb.Triangle PrimeOrb.Rectangle PrimeOrb.ResponseArea
open scoped Classical
set_option maxHeartbeats 1700000
set_option maxRecDepth 5500
variable {w r k : ℕ}


def Available (t : Fin (r+1) → Term w) (p : Fin (r+1)) (a b : ℤ) : Prop :=
  ∃ k, ∃ e : Label k → Label w, Function.Injective e ∧ Fits t p e a b

def Turn (t : Fin (r+1) → Term w) (p : Fin (r+1)) : Prop :=
  ∃ f g, Short t p f ∧ Short t p g ∧ 1 ≤ area (t p) f g

theorem tilt (hw : 0 < w) (t : Fin (r+1) → Term w) (ht : ∀ i, Binary (t i))
    (p : Fin (r+1)) (f : Quad w → ℤ)
    (h : Available t p (pairing f target) (-pairing f (read (t p)))) :
    ∃ g, Short t p g ∧ area (t p) g f ≠ 0 := by
  obtain ⟨k,e,he,h⟩ := h
  obtain ⟨g,hg,ne⟩ := escape hw t ht p he _ _ h
  refine ⟨g,hg,(polarized _ _ _).mpr ?_⟩
  rw [det,mul_comm (pairing g _),sub_eq_add_neg]
  simpa only [neg_mul] using ne

theorem positive (t : Fin (r+1) → Term w) (p : Fin (r+1))
    {f g : Quad w → ℤ} (hf : Short t p f) (hg : Short t p g)
    (h : area (t p) g f ≠ 0) : Turn t p := by
  have ne := (polarized _ _ _).mp h
  rcases lt_or_gt_of_ne ne with hn | hp
  · refine ⟨f,g,hf,hg,?_⟩
    rw [integer]
    have pos : 1 ≤ det (t p) f g := by unfold det at *; omega
    exact_mod_cast pos
  · refine ⟨g,f,hg,hf,?_⟩
    rw [integer]
    exact_mod_cast (by omega : 1 ≤ det (t p) g f)

/-- The pair of integers may select the cut. We only need a single
affordable cut for each direction. -/
theorem turn (hw : 0 < w) (t : Fin (r+1) → Term w) (ht : ∀ i, Binary (t i))
    (p : Fin (r+1)) (start : Available t p 0 1)
    (room : ∀ a b : ℤ, a ≠ 0 → Available t p a b) : Turn t p := by
  obtain ⟨k,e,he,h⟩ := start
  obtain ⟨f,hf,ne⟩ := escape hw t ht p he _ _ h
  simp only [zero_mul,one_mul,zero_add] at ne
  obtain ⟨g,hg,hg'⟩ := tilt hw t ht p f (room _ _ ne)
  exact positive t p hf hg hg'

theorem combine {A B C : ℕ} (hw : 0 < w) (t : Fin (r+1) → Term w) (p : Fin (r+1))
    {f g : Quad w → ℤ} (hf : masks A t p f) (ha : |pairing f (read (t p))| ≤ 2^(B*w))
    (hg : Short t p g) (fee : B+14 < C) (fee' : A+18 < C)
    (turns : area (t p) g f ≠ 0) : Separates C t := by
  let U := pairing g (read (t p))
  let V := pairing f (read (t p))
  let m := fun x => U*f x - V*g x
  have eq (u : Quad w → ℤ) : pairing m u = U * pairing f u - V * pairing g u := by
    simp only [pairing,m,sub_mul,mul_assoc,sum_sub_distrib,mul_sum]
  refine ⟨m,fun x => ?_,fun i => ?_,?_⟩
  · apply (abs_sub _ _).trans
    rw [abs_mul,abs_mul]
    refine (add_le_add (mul_le_mul hg.2 (hf.1 x) (abs_nonneg _) (by positivity))
      (mul_le_mul ha (hg.1.1 x) (abs_nonneg _) (by positivity))).trans ?_
    rw [← pow_add,← pow_add]
    have u := Nat.mul_le_mul_right w (show B+14+1 ≤ C by omega)
    have v := Nat.mul_le_mul_right w (show A+18+1 ≤ C by omega)
    rw [add_mul,add_mul,one_mul] at u v
    calc
      _ ≤ (2:ℤ)^(C*w-1) + 2^(C*w-1) :=
        add_le_add (pow_le_pow_right₀ (by decide) (by omega))
          (pow_le_pow_right₀ (by decide) (by omega))
      _ = _ := by rw [← two_mul,← pow_succ',Nat.sub_add_cancel (by omega)]
  · change pairing m _ = 0
    rw [eq]
    by_cases ih : i = p
    · subst i
      exact sub_eq_zero.mpr (mul_comm U V)
    · rw [hf.2 i ih,hg.1.2 i ih,mul_zero,mul_zero,sub_zero]
  · change pairing m target ≠ 0
    rw [eq]
    exact (polarized _ _ _).mp turns

theorem separate33 (hw : 0 < w) (t : Fin (r+1) → Term w) (p : Fin (r+1))
    (h : Turn t p) : Separates 33 t := by
  obtain ⟨g,f,hg,hf,h⟩ := h
  exact combine hw t p hf.1 hf.2 hg (by decide) (by decide) (by linarith)

/-- A single target mark forces one nonzero direction for every
restriction, independently of which columns and embeddings were tested. -/
theorem lock33 (hw : 0 < w) (t : Fin (r+1) → Term w) (ht : ∀ i, Binary (t i))
    (p : Fin (r+1)) (start : Available t p 0 1) (bad : ¬ Separates 33 t) :
    ∃ f, Short t p f ∧ pairing f target ≠ 0 ∧ pairing f (read (t p)) ≠ 0 ∧
    ¬ Available t p (pairing f target) (-pairing f (read (t p))) := by
  obtain ⟨k,e,he,h⟩ := start
  obtain ⟨f,hf,ne⟩ := escape hw t ht p he _ _ h
  simp only [zero_mul,one_mul,zero_add] at ne
  refine ⟨f,hf,ne,fun blind => ?_,fun av => ?_⟩
  · apply bad
    refine larger (C := 14) ⟨f,hf.1.1,fun i => ?_,ne⟩ (by decide)
    by_cases h : i = p
    · subst i; exact blind
    · exact hf.1.2 i h
  · obtain ⟨g,hg,ar⟩ := tilt hw t ht p f av
    exact bad (separate33 hw t p (positive t p hf hg ar))

/-- At w+2, deletion supplies the first mark unconditionally. -/
theorem lock54 (hw : 3 ≤ w) (t : Fin (w+2) → Term w) (ht : ∀ i, Binary (t i))
    (bad : ¬ Separates 54 t) (p : Fin (w+2)) :
    ∃ f, detects 33 t p f ∧
    ¬ Available t p (pairing f target) (-pairing f (read (t p))) := by
  obtain ⟨f,hf⟩ := Triangle.erase (r := w+1) t p
    (one_more hw _ (fun i => ht (p.succAbove i))) (by decide) bad
  refine ⟨f,hf,fun av => ?_⟩
  obtain ⟨g,hg,ar⟩ := tilt (by omega) t ht p f av
  exact bad (combine (B := 39) (by omega) t p hf.1 (Triangle.cost _ (ht p) hf.1.1) hg
    (by decide) (by decide) ar)

end PrimeOrb.Pencil
end
#print axioms PrimeOrb.Pencil.turn
#print axioms PrimeOrb.Pencil.separate33
#print axioms PrimeOrb.Pencil.lock33
#print axioms PrimeOrb.Pencil.lock54
