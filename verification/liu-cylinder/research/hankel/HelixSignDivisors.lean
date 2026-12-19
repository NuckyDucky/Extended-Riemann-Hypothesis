import HelixReversal
import HelixBand
import HelixTriple

/-! At any half-height, select by sign at the start or after removal
of the axes. The same divisors contribute, with complementary weights. -/
noncomputable section
namespace FieldTarget.CylinderThesis.Ellipse.Corners.Census
open Finset
variable {N t : ℕ} {e : ℤ}

def factorsOfSign (N : ℕ) (e : ℤ) := N.divisors.filter fun t => chi t = e

theorem div_pos' (ht : t ∈ N.divisors) : 0 < N/t := by
  have ⟨hd,hn⟩ := Nat.mem_divisors.mp ht
  exact Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero hn) hd) (Nat.pos_of_mem_divisors ht)

theorem residual_union (d : ℕ) (hN : 0 < N) (he : e = 1 ∨ e = -1) :
    subsetMarks d N (tone e) =
      ⋃ t ∈ (factorsOfSign N e : Set ℕ), fixedClass d (N/t) t := by
  ext r
  simp only [Set.mem_iUnion,factorsOfSign,mem_coe,mem_filter]
  constructor
  · rintro ⟨⟨b,c,h,hr⟩,ht⟩
    have hc : c ∈ N.divisors := Nat.mem_divisors.mpr
      ⟨h ▸ dvd_mul_left _ _,hN.ne'⟩
    have hb : 0 < b := Nat.pos_of_mul_pos_left (Nat.pos_of_mul_pos_right (h.symm ▸ hN))
    exact ⟨c,⟨hc,(tone_iff he hb).mp (hr ▸ ht)⟩,
      b,Nat.eq_div_of_mul_eq_left (Nat.pos_of_mem_divisors hc).ne' h,hr⟩
  · rintro ⟨c,⟨hc,hchi⟩,b,h,hr⟩
    have hb : 0 < b := Nat.pos_of_mul_pos_left (h.symm ▸ div_pos' hc)
    exact ⟨⟨b,c,by rw [h,Nat.div_mul_cancel (Nat.mem_divisors.mp hc).1],hr⟩,
      by rw [hr];exact (tone_iff he hb).mpr hchi⟩

theorem origin_union (d : ℕ) (hN : 0 < N) (he : e = 1 ∨ e = -1) :
    rawMarks d N (tone e) =
      ⋃ t ∈ (factorsOfSign N e : Set ℕ), startClass d (N/t) t := by
  ext r
  simp only [Set.mem_iUnion,factorsOfSign,mem_coe,mem_filter]
  constructor
  · rintro ⟨⟨b,c,h,hr⟩,ht⟩
    have heq : weight r.1*c*b = N := by rwa [mul_right_comm]
    have hc : weight r.1*c ∈ N.divisors := Nat.mem_divisors.mpr ⟨⟨b,heq.symm⟩,hN.ne'⟩
    have hb : 0 < b := Nat.pos_of_mul_pos_left (heq.symm ▸ hN)
    have hz : chi (weight r.1*c) = e := (tone_iff he hb).mp (by rwa [← start_color r hr])
    exact ⟨_,⟨hc,hz⟩,c,rfl,by rw [← Nat.eq_div_of_mul_eq_right (Nat.pos_of_mem_divisors hc).ne' heq];exact hr⟩
  · rintro ⟨t,⟨ht,hchi⟩,c,h,hr⟩
    exact ⟨⟨N/t,c,by rw [mul_right_comm,h,Nat.mul_div_cancel' (Nat.mem_divisors.mp ht).1],hr⟩,
      by rw [start_color r hr,h];exact (tone_iff he (div_pos' ht)).mpr hchi⟩

#print axioms residual_union
#print axioms origin_union
end FieldTarget.CylinderThesis.Ellipse.Corners.Census
