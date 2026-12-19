import HelixSlotStart
import HelixAssignments

/-! The initial pairs of all readable grids are indexed by the divisors of the reduced half-height. -/
noncomputable section
namespace FieldTarget.CylinderThesis.Ellipse.Corners.Census
open Finset ArithmeticFunction
variable {N d m t : ℕ}


variable {ps : List ℕ}

def singleSlot (d m a : ℕ) : Fin (d+2) → ℕ := Fin.cons (m/a) (Fin.cons a (fun _ => 1))

theorem single_member (d : ℕ) (ha : t ∈ m.divisors) : singleSlot d m t ∈ assignments (d+2) m := by
  change weight (singleSlot d m t) = m
  rw [singleSlot,head_weight,head_weight]
  simpa [weight] using Nat.div_mul_cancel (Nat.mem_divisors.mp ha).1

theorem slot_divides {q : ℕ} (hm : 0 < m) {v : Fin q → ℕ} (hv : v ∈ assignments q m)
    (i : Fin q) : v i ∈ m.divisors := by
  refine Nat.mem_divisors.mpr ⟨?_,hm.ne'⟩
  change weight v = m at hv
  rw [← hv]
  exact dvd_prod_of_mem v (mem_univ i)

def firstPairs (ps : List ℕ) (N : ℕ) :=
  (fun g : GridRead ps.length => g 0) '' pairedSet ps N (· ≠ 0)

def firstWith (d k m t : ℕ) := slotGrid k m (singleSlot d m t) 0

theorem single_index (d m t : ℕ) : singleSlot d m t 1 = t := by
  change Fin.tail (singleSlot d m t) 0 = t
  simp [singleSlot]

theorem first_pairs (hi : independent ps) (k : ℕ) (hm : 0 < m) (h3 : ¬3 ∣ m) :
    Set.BijOn (firstWith ps.length k m) (m.divisors : Set ℕ) (firstPairs ps (3^k*m)) := by
  have hb := slot_bijection hi k hm h3
  constructor
  · exact fun a ha => ⟨_,hb.mapsTo (single_member _ ha),rfl⟩
  constructor
  · intro a ha b hb he
    have h := (slot_first_iff hi k hm h3 (single_member _ ha) (single_member _ hb)).mp he
    simpa only [single_index] using h
  · rintro _ ⟨g,hg,rfl⟩
    obtain ⟨v,hv,rfl⟩ := hb.surjOn hg
    have ht := slot_divides hm hv 1
    refine ⟨v 1,ht,(slot_first_iff hi k hm h3 (single_member _ ht) hv).mpr ?_⟩
    rw [single_index]

theorem first_pairs_count (hi : independent ps) (k : ℕ) (hm : 0 < m) (h3 : ¬3 ∣ m) :
    (firstPairs ps (3^k*m)).ncard = m.divisors.card := by
  rw [← (first_pairs hi k hm h3).ncard_eq,Set.ncard_coe_finset]

#print axioms first_pairs
#print axioms first_pairs_count
end FieldTarget.CylinderThesis.Ellipse.Corners.Census
