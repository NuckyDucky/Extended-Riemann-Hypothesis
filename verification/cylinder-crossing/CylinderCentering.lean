import CylinderAlternating

/-!
# Exact centering at all three-site marginals

The four external bits and two internal bits create at most 64 tests
per original product. The same coarse witness handles all of them.
Alternating the external bits loses no coefficient size.
-/
noncomputable section
open Finset Filter
open OAI.NumberTheory.Transcendence.Tensor.Diagonal.Crossing
open scoped Classical

namespace FieldTarget.CylinderTest
open AxisTables


variable {w r C D : ℕ}

theorem bit_size (s : Signs) : |parity s| = 1 := by
  have unit (b : Bool) : |sign b| = 1 := by cases b <;> norm_num [sign]
  simp [parity,abs_mul,unit]

theorem center (h : Tests C D w) (t : Fin r → Term (w+1))
    (ht : ∀ j, Ordinary (t j)) (hr : r*64 ≤ 2^(w/D)) : Centered C t := by
  choose z hz eq using fun j (s : Signs) => split_table (t j) (ht j)
    (insertBit s.1) (insertBit s.2.1) (insertBit s.2.2.1) (insertBit s.2.2.2)
  let I := Fin r × Signs × Two
  have size : Fintype.card I = r*64 := by simp [I,Signs,Two]
  let e := Fintype.equivFinOfCardEq size
  let T (i : I) := z i.1 i.2.1 i.2.2
  obtain ⟨f,bound,kill,win⟩ := h _ (fun i => T (e.symm i)) hr (fun i => hz _ _ _)
  have zero (j : Fin r) (s : Signs) (k : Two) :
      ∑ x, f x * read (z j s k) x = 0 := by
    simpa only [Equiv.symm_apply_apply,T] using kill (e (j,s,k))
  refine ⟨alternating f,fun y => ?_,fun j => ?_,?_,invisible f⟩
  · unfold alternating
    rw [abs_mul,bit_size,one_mul]
    exact (bound _).trans (pow_le_pow_right₀ (by norm_num) (by nlinarith))
  · rw [alternate_sum]
    simp only [mul_sum,mul_left_comm (f _) (parity _)]
    rw [sum_comm]
    refine sum_eq_zero fun s _ => ?_
    rw [← mul_sum]
    apply mul_eq_zero_of_right
    have q (x : Quad w) :
        read (t j) (liftBits s x) = ∑ k, read (z j s k) x := eq j s _ _ _ _
    simp_rw [q,mul_sum]
    rw [sum_comm]
    exact sum_eq_zero fun k _ => zero j s k
  · rw [visible]
    exact mul_ne_zero (by decide) win

theorem room (hD : 0 < D) (hw : 13*D ≤ w) (hr : r ≤ 2^((w+1)/(2*D))) :
    r*64 ≤ 2^(w/D) := by
  refine le_trans (Nat.mul_le_mul_right 64 hr) ?_
  rw [show 64 = (2:ℕ)^6 by decide,← pow_add]
  apply Nat.pow_le_pow_right (by decide)
  apply (Nat.le_div_iff_mul_le hD).mpr
  have := Nat.div_mul_le_self (w+1) (2*D)
  nlinarith

def Centering : Prop :=
  ∃ C D : ℕ, 0 < D ∧ ∃ᶠ w : ℕ in atTop,
    ∀ (r : ℕ) (t : Fin r → Term w), r ≤ 2^(w/D) →
    (∀ j, Ordinary (t j)) → Centered C t

theorem centering_iff_separation : Centering ↔ Separation := by
  constructor
  · rintro ⟨C,D,hD,late⟩
    apply counts_iff_separation.mp
    refine ⟨C,D,hD,late.mono ?_⟩
    intro w h r t hr ht _ _
    obtain ⟨f,bound,hz,ne,_⟩ := h r t hr ht
    exact ⟨f,bound,hz,ne⟩
  · rintro ⟨C,D,hD,late⟩
    refine ⟨C,2*D,by omega,frequently_atTop.mpr ?_⟩
    intro n
    obtain ⟨w,hw,h⟩ := frequently_atTop.mp late (max n (13*D))
    exact ⟨w+1,by omega,fun r t hr ht => center h t ht (room hD (by omega) hr)⟩

theorem centering_iff : Centering ↔ RootedPrice.Obstruction :=
  centering_iff_separation.trans equivalence

end FieldTarget.CylinderTest
end

#print axioms FieldTarget.CylinderTest.bit_size
#print axioms FieldTarget.CylinderTest.center
#print axioms FieldTarget.CylinderTest.room
#print axioms FieldTarget.CylinderTest.centering_iff_separation
#print axioms FieldTarget.CylinderTest.centering_iff
