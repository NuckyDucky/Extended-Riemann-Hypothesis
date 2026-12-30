import PrimeOrbRectangle29

/-!
# A weighted sum on the odd scales

Every saturated legal profile has the same total weighted mass. A term with
slack is bounded by a saturated profile with the same second width. The
unweighted predecessor is CylinderScale in the cylinder-crossing project.
-/
noncomputable section
open Finset Filter FieldTarget FieldTarget.CylinderTest FieldTarget.AxisTables
open OAI.NumberTheory.Transcendence.Tensor.Diagonal.Crossing
open scoped Classical
namespace PrimeOrb.Rectangle
set_option linter.concreteInstances false
set_option maxHeartbeats 1200000

variable {w k r B C b s : ℕ}

theorem scale (hw : 0 < w) (hs : s ≤ 2*w) (t : Fin r → Term w)
    (ht : ∀ j, Faces B (t j)) (hb : 0 < b) (bits : 2^b ≤ 2^(C*w)+1)
    (room : (b + (3*w+2*B)) * (∑ j, load (t j) s) ≤ b * 2^(2*w)) :
    Separates C t := by
  rcases le_total w s with hw'|hw'
  · apply rectangle hw (show s-w ≤ w by omega) t ht hb bits
    refine (Nat.mul_le_mul_right _ (show b+(2*w+(s-w)+2*B) ≤ b+(3*w+2*B) by omega)).trans ?_
    apply le_of_mul_le_mul_right _ (show 0 < (2:ℕ)^(2*w-s) by positivity)
    simp_rw [load_right _ hw' hs] at room
    rw [mul_assoc,mul_assoc b,← pow_add,show w+(s-w)+(2*w-s) = 2*w by omega, sum_mul]
    exact room
  · apply reverse_cut t
    apply rectangle hw (Nat.sub_le w s) _ (fun j => reverse_faces (ht j)) hb bits
    refine (Nat.mul_le_mul_right _ (show b+(2*w+(w-s)+2*B) ≤ b+(3*w+2*B) by omega)).trans ?_
    apply le_of_mul_le_mul_right _ (show 0 < (2:ℕ)^s by positivity)
    simp_rw [load_left _ hw'] at room
    rw [mul_assoc,mul_assoc b,← pow_add,show w+(w-s)+s = 2*w by omega, sum_mul]
    exact room

theorem scale_power (hw : 0 < w) (hs : s ≤ 2*w) (t : Fin r → Term w)
    (ht : ∀ j, Binary (t j)) (hc : 0 < C)
    (room : (C+3) * (∑ j, load (t j) s) ≤ C * 2^(2*w)) :
    Separates C t := by
  apply scale hw hs t (fun j => bits (ht j)) (Nat.mul_pos hc hw) (Nat.le_succ _)
  rw [mul_zero,add_zero,← add_mul,mul_right_comm (C+3),mul_right_comm C w]
  exact Nat.mul_le_mul_right w room

private theorem geom (m n : ℕ) :
    2*2^m + 3*(∑ i ∈ range n, (2:ℕ)^(m+2*i+1)) = 2*2^(m+2*n) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ, mul_add, ← add_assoc, ih,
        show m+2*(n+1) = (m+2*n+1)+1 by omega, pow_succ, pow_succ]
    ring

def mass (w : ℕ) (f : ℕ → ℕ) : ℕ :=
  2 * f 0 + 2 * f (2*w) + 3 * ∑ i ∈ range w, f (2*i+1)

theorem budget (t : Term w) : mass w (load t) ≤ 4 * 2^(2*w) := by
  have width := t.width
  have h0 : load t 0 ≤ 2^(2*t.u) := min_le_right _ _
  have h1 : load t (2*w) ≤ 2^(2*t.v) := by
    simpa only [Nat.sub_self,add_zero] using
      (show load t (2*w) ≤ 2^(2*t.v+(2*w-2*w)) from min_le_left _ _)
  have le : 2*load t 0 + 3*(∑ i ∈ range t.v, load t (2*i+1)) ≤ 2*2^(2*w) := by
    calc
      _ ≤ 2*2^(2*t.u) + 3*∑ i ∈ range t.v, (2:ℕ)^(2*t.u+2*i+1) := by
        refine Nat.add_le_add (Nat.mul_le_mul_left _ h0) (Nat.mul_le_mul_left _ (sum_le_sum ?_))
        intro i _
        rw [add_assoc]
        exact min_le_right _ _
      _ = 2*2^(2*t.u+2*t.v) := geom _ _
      _ ≤ _ := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) (by omega))
  have re : 2*load t (2*w) +
      3*(∑ i ∈ range (w-t.v), load t (2*(t.v+i)+1)) ≤ 2*2^(2*w) := by
    calc
      _ ≤ 2*2^(2*t.v) + 3*∑ i ∈ range (w-t.v), (2:ℕ)^(2*t.v+2*i+1) := by
        refine Nat.add_le_add (Nat.mul_le_mul_left _ h1) (Nat.mul_le_mul_left _ ?_)
        rw [← sum_range_reflect (fun i => (2:ℕ)^(2*t.v+2*i+1)) (w-t.v)]
        apply sum_le_sum
        intro i hi
        have := mem_range.mp hi
        refine (min_le_left _ _).trans ?_
        exact Nat.pow_le_pow_right (by decide) (by omega)
      _ = 2*2^(2*t.v+2*(w-t.v)) := geom _ _
      _ ≤ _ := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) (by omega))
  have split := sum_range_add (fun i => load t (2*i+1)) t.v (w-t.v)
  rw [show t.v+(w-t.v) = w by omega] at split
  unfold mass
  rw [split]
  omega

theorem find_scale {p q : ℕ} (t : Fin r → Term w) (room : p*(4*r) ≤ q*(3*w+4)) :
    ∃ s ≤ 2*w, p * (∑ j, load (t j) s) ≤ q * 2^(2*w) := by
  let F := fun i => ∑ j, load (t j) i
  have cost : mass w F ≤ r * (4*2^(2*w)) := by
    calc
      _ = ∑ j, mass w (load (t j)) := by
        unfold mass F
        simp only [sum_add_distrib,← mul_sum]
        rw [sum_comm (s := range w)]
      _ ≤ ∑ _j : Fin r, 4*2^(2*w) := sum_le_sum fun j _ => budget (t j)
      _ = _ := by simp
  by_contra! miss
  have left : q*2^(2*w) < p * F 0 := miss 0 (by omega)
  have right : q*2^(2*w) < p * F (2*w) := miss _ le_rfl
  have middle : w * (q*2^(2*w)) ≤ p * ∑ i ∈ range w, F (2*i+1) := by
    rw [mul_sum]
    simpa using sum_le_sum (s := range w)
      (f := fun _ => q*2^(2*w)) (g := fun i => p*F (2*i+1))
      (fun i hi => (miss (2*i+1) (by have := mem_range.mp hi; omega)).le)
  have cheap : p*mass w F ≤ (3*w+4)*(q*2^(2*w)) := calc
    _ ≤ p*(r*(4*2^(2*w))) := Nat.mul_le_mul_left _ cost
    _ = p*(4*r)*2^(2*w) := by ring
    _ ≤ q*(3*w+4)*2^(2*w) := Nat.mul_le_mul_right _ room
    _ = _ := by ring
  unfold mass at cheap
  rw [mul_add,mul_add,mul_left_comm p 2,mul_left_comm p 2,mul_left_comm p 3,
    add_mul,mul_assoc 3] at cheap
  omega

theorem linear (hw : 0 < w) (t : Fin r → Term w) (ht : ∀ j, Binary (t j))
    (hc : 0 < C) (room : (C+3)*(4*r) ≤ C*(3*w+4)) : Separates C t := by
  obtain ⟨s,hs,h⟩ := find_scale t room
  exact scale_power hw hs t ht hc h

theorem six (hw : 0 < w) (t : Fin r → Term w) (ht : ∀ j, Binary (t j))
    (room : 6*r ≤ 3*w+4) : Separates 6 t :=
  linear hw t ht (by decide) (by omega)

def Gap (t : Fin r → Term w) (s g : ℕ) : Prop :=
  ∀ j, 2*(t j).v + g ≤ s ∨ 2*(t j).u + s + g ≤ 2*w

theorem scaled_gap {g : ℕ} (hs : s ≤ 2*w) (t : Fin r → Term w)
    (hg : Gap t s g) :
    (∑ j, load (t j) s) * 2^g ≤ r*2^(2*w) := by
  rw [sum_mul]
  calc
    _ ≤ ∑ _j : Fin r, (2:ℕ)^(2*w) := by
      apply sum_le_sum
      intro j _
      rcases hg j with h|h
      · refine (Nat.mul_le_mul_right _ (min_le_left _ _)).trans ?_
        rw [← pow_add]
        exact Nat.pow_le_pow_right (by decide) (by omega)
      · refine (Nat.mul_le_mul_right _ (min_le_right _ _)).trans ?_
        rw [← pow_add]
        exact Nat.pow_le_pow_right (by decide) (by omega)
    _ = _ := by simp

theorem height_one {g : ℕ} (hw : 0 < w) (hs : s ≤ 2*w) (t : Fin r → Term w)
    (ht : ∀ j, Faces B (t j)) (hg : Gap t s g)
    (room : (1+(3*w+2*B))*r ≤ 2^g) : Separates 0 t := by
  apply scale hw hs t ht (show 0 < 1 by decide) (by simp)
  rw [one_mul]
  apply le_of_mul_le_mul_right _ (show 0 < (2:ℕ)^g by positivity)
  rw [mul_assoc]
  refine (Nat.mul_le_mul_left _ (scaled_gap hs t hg)).trans ?_
  rw [← mul_assoc, mul_comm (2^(2*w))]
  exact Nat.mul_le_mul_right _ room

/-- The unresolved input can be confined to lists expensive at every scale.
This is a predicate on each individual list, with the same C and D. -/
def Dense (C : ℕ) (t : Fin r → Term w) : Prop :=
  ∀ s ≤ 2*w, C * 2^(2*w) < (C+3) * ∑ j, load (t j) s

theorem tests_iff {D : ℕ} (hw : 0 < w) (hc : 0 < C) :
    Tests C D w ↔ ∀ r (t : Fin r → Term w), r ≤ 2^(w/D) →
      (∀ j, Binary (t j)) → Dense C t → Separates C t := by
  refine ⟨fun p r t h hs _ => p r t h hs,fun p r t h ht => ?_⟩
  by_cases hd : Dense C t
  · exact p r t h ht hd
  unfold Dense at hd
  push Not at hd
  obtain ⟨s,hs,room⟩ := hd
  exact scale_power hw hs t ht hc room

end PrimeOrb.Rectangle
end
#print axioms PrimeOrb.Rectangle.scale
#print axioms PrimeOrb.Rectangle.budget
#print axioms PrimeOrb.Rectangle.linear
#print axioms PrimeOrb.Rectangle.six
#print axioms PrimeOrb.Rectangle.height_one
#print axioms PrimeOrb.Rectangle.tests_iff
