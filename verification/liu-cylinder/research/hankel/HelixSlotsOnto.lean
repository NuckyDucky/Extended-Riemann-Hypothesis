import HelixSlots

/-! Put the entire power of three in the scale slot. Every visible grid is reached. -/
noncomputable section
namespace FieldTarget.CylinderThesis.Ellipse.Corners.Census
open Finset ArithmeticFunction
variable {N d m t : ℕ}


def litMarks (d N : ℕ) := pairedMarks d N (· ≠ 0)

theorem slot_live (k : ℕ) (hm : 0 < m) (h3 : ¬3 ∣ m)
    {v : Fin (d+2) → ℕ} (hv : v ∈ assignments (d+2) m) :
    slotMark k v ∈ litMarks d (3^k*m) := by
  refine ⟨slot_member k hv,?_⟩
  change weight v = m at hv
  rw [slots_weight] at hv
  have hn : ¬3 ∣ weight (Fin.tail (Fin.tail v)) :=
    fun h => h3 (hv ▸ dvd_mul_of_dvd_left (dvd_mul_of_dvd_left h _) _)
  have hc : ¬3 ∣ v 0 := fun h => h3 (hv ▸ dvd_mul_of_dvd_right h _)
  have hb : Fin.tail v 0 ≠ 0 := by
    intro h
    rw [h,mul_zero,zero_mul] at hv
    omega
  have hcolor : (slotMark k v).2 ≠ 0 := by
    apply mul_ne_zero _ (mt (chi_zero _).mp hc)
    positivity
  exact mul_ne_zero (mul_ne_zero (mt (chi_zero _).mp hn) hcolor) hcolor

theorem slot_fill (k : ℕ) {r : Mark d} (hr : r ∈ litMarks d (3^k*m)) :
    ∃ v ∈ assignments (d+2) m, slotMark k v = r := by
  obtain ⟨⟨b,c,hw,hz⟩,hp⟩ := hr
  change chi (weight r.1) * r.2 * r.2 ≠ 0 at hp
  have h1 : ¬3 ∣ weight r.1 := by
    intro h
    rw [(chi_zero _).mpr h,zero_mul,zero_mul] at hp
    contradiction
  have h2 : ¬3 ∣ c := by
    intro h
    rw [hz,(chi_zero _).mpr h,mul_zero,mul_zero] at hp
    contradiction
  have h3 := ((Nat.prime_three.coprime_iff_not_dvd.mpr h1).mul_right
    (Nat.prime_three.coprime_iff_not_dvd.mpr h2)).pow_left k
  have hb : 3^k ∣ b := by
    apply h3.dvd_of_dvd_mul_left
    rw [mul_right_comm,hw]
    exact dvd_mul_right _ _
  obtain ⟨a,rfl⟩ := hb
  have he : weight r.1 * a * c = m := by
    apply mul_left_cancel₀ (by positivity : 3^k ≠ (0:ℕ))
    rw [← hw]
    ac_rfl
  refine ⟨Fin.cons c (Fin.cons a r.1),?_,?_⟩
  · change weight _ = _
    rw [slots_weight]
    simpa only [Fin.tail_cons,Fin.cons_zero] using he
  · exact Prod.ext (by simp [slotMark]) (by simp [slotMark,hz])

theorem slot_image (d k : ℕ) (hm : 0 < m) (h3 : ¬3 ∣ m) :
    slotMark k '' assignments (d+2) m = litMarks d (3^k*m) := by
  ext r
  constructor
  · rintro ⟨v,hv,rfl⟩
    exact slot_live k hm h3 hv
  · exact slot_fill k

#print axioms slot_live
#print axioms slot_fill
#print axioms slot_image
end FieldTarget.CylinderThesis.Ellipse.Corners.Census
