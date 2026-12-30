import PrimeOrbTwo29
import PrimeOrbHalves29
import PrimeOrbEighths29

/-!
# Uniform height for the simultaneous two-cut tests

One may pad the split of each column independently before choosing
the common cut. Reflection uses the complementary padded split.
-/
noncomputable section
namespace PrimeOrb.Flags
open Finset FieldTarget FieldTarget.AxisTables FieldTarget.CylinderTest
open OAI.NumberTheory.Transcendence.Tensor.Diagonal.Crossing
open PrimeOrb.Ordered (Steps earlier tri card_steps twice_tri)
attribute [local instance 2000] instDecidableEqFin
set_option linter.concreteInstances false
set_option maxHeartbeats 1900000
set_option maxRecDepth 7500
variable {w b h m l r : ℕ} {P Q : Type}


def Feasible (v : Fin r → ℕ) (w b h : ℕ) : Prop :=
  ∃ i m : ℕ, 0 < m ∧ m ≤ 2^w ∧ Room w m b h (p v w i) (q v i)

theorem padded (t : Fin r → Term w) (ht : ∀ j, Binary (t j))
    (v : Fin r → ℕ) (hv : ∀ j, (t j).v ≤ v j) (hu : ∀ j, (t j).u+v j ≤ w)
    (hw : 0 < w) (hb : 0 < b) (hh : 0 < h) (hr : Feasible v w b h) : Separates (h+b+2) t := by
  obtain ⟨i,m,hm,hn,hr⟩ := hr
  let S := univ.filter (fun j => v j ≤ i)
  let T := univ.filter (fun j => i < v j)
  have all (j) : j ∈ S ∨ j ∈ T := by simpa only [S,T,mem_filter,mem_univ,true_and] using le_or_gt (v j) i
  apply cuts t ht S T all hw hm hn hb hh
  apply room_mono _ _ hr
  · apply sum_le_sum
    intro j _
    exact Nat.pow_le_pow_right (by decide) (Nat.le_sub_of_add_le (hu j))
  · exact sum_le_sum fun j _ => Nat.pow_le_pow_right (by decide) (hv j)

theorem oriented (t : Fin r → Term w) (ht : ∀ j, Binary (t j))
    (v : Fin r → ℕ) (hv : ∀ j, (t j).v ≤ v j) (hu : ∀ j, (t j).u+v j ≤ w)
    (hw : 0 < w) (hb : 0 < b) (hh : 0 < h)
    (hr : Feasible v w b h ∨ Feasible (fun j => w-v j) w b h) : Separates (h+b+2) t := by
  rcases hr with hr|hr
  · exact padded t ht v hv hu hw hb hh hr
  · apply Rectangle.reverse_cut
    apply padded _ (fun j => CylinderShop.flip_binary (ht j)) _ _ _ hw hb hh hr
    · exact fun j => Nat.le_sub_of_add_le (hu j)
    · intro j
      change (t j).v+(w-v j) ≤ w
      have := hv j
      have := hu j
      omega

theorem transport (t : Fin r → Term w) (ht : ∀ j, Binary (t j))
    (hw : 0 < w) (hb : 0 < b) (hh : 0 < h)
    (hr : ∀ v : Fin r → ℕ, (∀ j, v j ≤ w) →
      Feasible v w b h ∨ Feasible (fun j => w-v j) w b h) : Separates (h+b+2) t := by
  let v := fun j => (t j).v
  have low : ∀ j, v j ≤ w := fun j => (Nat.le_add_left _ _).trans (t j).width
  exact oriented t ht v (fun _ => le_rfl) (fun j => (t j).width) hw hb hh (hr v low)

theorem use_halves {v : Fin r → ℕ} (f : Halves.Fits v w) : Feasible v w 38 8557 := by
  obtain ⟨i,m,hm,hn,low,high⟩ := f
  refine ⟨i,m,hm,hn,?_,?_⟩
  · omega
  · rw [mul_assoc 199] at high
    rw [mul_assoc 2]
    omega

theorem use_eighths {v : Fin r → ℕ} (f : Eighths.Fits v w) : Feasible v w 398 805597 := by
  obtain ⟨i,m,hm,hn,low,high⟩ := f
  refine ⟨i,m,hm,hn,?_,?_⟩
  · omega
  · rw [mul_assoc 1999] at high
    rw [mul_assoc 2]
    omega

/-- The lower height choice. -/
theorem three_halves (t : Fin r → Term w) (ht : ∀ j, Binary (t j))
    (hr : 2*r+25 ≤ 3*w) : Separates 8597 t := by
  apply transport t ht (by omega) (b := 38) (h := 8557) (by decide) (by decide)
  exact fun v hv => (Halves.tight v hv hr).imp use_halves use_halves

/-- Up to floor((8w−97)/5) arbitrary legal signed columns. -/
theorem eight_fifths (t : Fin r → Term w) (ht : ∀ j, Binary (t j))
    (hr : 5*r+97 ≤ 8*w) : Separates 805997 t := by
  apply transport t ht (by omega) (b := 398) (h := 805597) (by decide) (by decide)
  exact fun v hv => (Eighths.schedule v hv hr).imp use_eighths use_eighths

end PrimeOrb.Flags
end
#print axioms PrimeOrb.Flags.padded
#print axioms PrimeOrb.Flags.oriented
#print axioms PrimeOrb.Flags.three_halves
#print axioms PrimeOrb.Flags.eight_fifths
