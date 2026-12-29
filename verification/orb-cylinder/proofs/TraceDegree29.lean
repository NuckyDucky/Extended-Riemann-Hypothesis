import Mathlib.Algebra.Quaternion
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Tactic

/-! Reduce degree-d observations of unit quaternions into a cube of
(d+1)^3 slots. Reflection places terms with one real coordinate in the
opposite corner of the cube. -/
noncomputable section
namespace FieldTarget.TraceDegree29

variable {ι : Type*}

def unit (q : ι → Quaternion ℝ) : Prop := ∀ i,
  (q i).re^2 + (q i).imI^2 + (q i).imJ^2 + (q i).imK^2 = 1

def mono (q : ι → Quaternion ℝ) (u a b c : ℕ) : ι → ℝ :=
  fun i => (q i).re^u * (q i).imI^a * (q i).imJ^b * (q i).imK^c

abbrev Box (d : ℕ) := Fin (d+1) × Fin (d+1) × Fin (d+1)

def slot (d : ℕ) (q : ι → Quaternion ℝ) (s : Box d) : ι → ℝ :=
  if s.1.val+s.2.1.val+s.2.2.val ≤ d then mono q 0 s.1 s.2.1 s.2.2
  else mono q 1 (d-s.1.val) (d-s.2.1.val) (d-s.2.2.val)

theorem reduce (S : Submodule ℝ (ι → ℝ)) {q : ι → Quaternion ℝ}
    (hq : unit q) (d : ℕ) (g : ι → ℝ)
    (hs : ∀ s, slot d q s * g ∈ S)
    (u a b c : ℕ) (h : u+a+b+c ≤ d) :
    mono q u a b c * g ∈ S := by
  induction u using Nat.twoStepInduction generalizing a b c with
  | zero =>
    let s : Box d := (⟨a,by omega⟩,⟨b,by omega⟩,⟨c,by omega⟩)
    have he : slot d q s = mono q 0 a b c := by
      unfold slot
      rw [if_pos (show a+b+c ≤ d by omega)]
    rw [← he]
    exact hs s
  | one =>
    let s : Box d := (⟨d-a,by omega⟩,⟨d-b,by omega⟩,⟨d-c,by omega⟩)
    have he : slot d q s = mono q 1 a b c := by
      simp only [slot,s]
      rw [if_neg (by omega),show d-(d-a)=a by omega,
        show d-(d-b)=b by omega,show d-(d-c)=c by omega]
    rw [← he]
    exact hs s
  | more u ih _ =>
    have e : mono q (u+2) a b c * g =
        mono q u a b c * g - mono q u (a+2) b c * g -
        mono q u a (b+2) c * g - mono q u a b (c+2) * g := by
      funext i
      have he : (q i).re^2 = 1-(q i).imI^2-(q i).imJ^2-(q i).imK^2 := by
        linarith [hq i]
      simp only [Pi.mul_apply,Pi.sub_apply,mono,pow_add,he]
      ring
    rw [e]
    exact S.sub_mem (S.sub_mem (S.sub_mem (ih a b c (by omega))
      (ih (a+2) b c (by omega))) (ih a (b+2) c (by omega))) (ih a b (c+2) (by omega))

/-- Columns polynomial in two unit inputs, with separate degree caps.
The coefficients may be arbitrary functions of all other slots. -/
def space (q r : ι → Quaternion ℝ) (d e : ℕ) : Submodule ℝ (ι → ℝ) :=
  Submodule.span ℝ {f | ∃ u a b c v x y z : ℕ,
    u+a+b+c ≤ d ∧ v+x+y+z ≤ e ∧ f = mono q u a b c * mono r v x y z}

def generator (q r : ι → Quaternion ℝ) (d e : ℕ) (s : Box d × Box e) :=
  slot d q s.1 * slot e r s.2

theorem span_le {q r : ι → Quaternion ℝ} (hq : unit q) (hr : unit r) (d e : ℕ) :
    space q r d e ≤ Submodule.span ℝ (Set.range (generator q r d e)) := by
  apply Submodule.span_le.mpr
  rintro f ⟨u,a,b,c,v,x,y,z,hu,hv,rfl⟩
  apply reduce _ hq d _ _ u a b c hu
  intro s
  rw [mul_comm]
  apply reduce _ hr e _ _ v x y z hv
  intro t
  rw [mul_comm]
  exact Submodule.subset_span ⟨(s,t),rfl⟩

theorem rank [Fintype ι] {κ : Type*} [Fintype κ] (F : Matrix ι κ ℝ)
    {q r : ι → Quaternion ℝ} (hq : unit q) (hr : unit r) (d e : ℕ)
    (h : ∀ j, F.col j ∈ space q r d e) :
    F.rank ≤ (d+1)^3 * (e+1)^3 := by
  have hs : Submodule.span ℝ (Set.range F.col) ≤
      Submodule.span ℝ (Set.range (generator q r d e)) := by
    apply Submodule.span_le.mpr
    rintro _ ⟨j,rfl⟩
    exact span_le hq hr d e (h j)
  rw [← Matrix.finrank_span_range_col]
  refine (Submodule.finrank_mono hs).trans ?_
  refine (finrank_range_le_card (R := ℝ) (generator q r d e)).trans_eq ?_
  simp [Box]
  ring

#print axioms reduce
#print axioms span_le
#print axioms rank
end FieldTarget.TraceDegree29
