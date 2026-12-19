import HelixOrigin
import HelixShades

/-! A nonzero first difference determines its amplitude and remaining
factor. Erasing the color counts its entire fibre by a silent population. -/
noncomputable section
namespace FieldTarget.CylinderThesis.Ellipse.Corners.Census
variable {d b T : ℕ}

def startClass (d b T : ℕ) : Set (Mark d) :=
  {r | ∃ c : ℕ, weight r.1 * c = T ∧ r.2 = 2*(b:ℤ)*chi c}

theorem start_color (r : Mark d) {u c : ℕ} (hr : r.2 = 2*(u:ℤ)*chi c) :
    atStart r = 2*(u:ℤ)*chi (weight r.1*c) := by
  rw [atStart,hr,chi_mul]
  ring

theorem start_amplitude (hb : 0 < b) (hc : chi T ≠ 0) :
    rawMarks d (b*T) (· = 2*(b:ℤ)*chi T) = startClass d b T := by
  ext r
  constructor
  · rintro ⟨⟨u,c,h,hr⟩,he⟩
    change atStart r = 2*(b:ℤ)*chi T at he
    rw [start_color r hr] at he
    have hu : u = b := by
      unfold chi at he hc
      split_ifs at he hc <;> omega
    subst u
    refine ⟨c,Nat.eq_of_mul_eq_mul_left hb ?_,hr⟩
    rw [← h]
    ring
  · rintro ⟨c,h,hr⟩
    exact ⟨⟨b,c,by rw [← h];ring,hr⟩,by rw [start_color r hr,h]⟩

theorem start_class_count (d b : ℕ) (ht : 0 < T) :
    (startClass d b T).ncard = equalCount d (3*T) := by
  have hi : Set.InjOn eraseColor (startClass d b T) := by
    rintro ⟨x,p⟩ ⟨c,hc,rfl⟩ ⟨y,q⟩ ⟨a,ha,rfl⟩ he
    have heq : x = y := congrArg Prod.fst he
    subst y
    change weight x * c = T at hc
    change weight x * a = T at ha
    have hp : 0 < weight x := Nat.pos_of_mul_pos_right (hc.symm ▸ ht)
    have := Nat.eq_of_mul_eq_mul_left hp (hc.trans ha.symm)
    rw [this]
  have him : eraseColor '' startClass d b T = quiet d (3*T) := by
    ext r
    rw [quiet_iff (by positivity)]
    constructor
    · rintro ⟨s,⟨c,hc,_⟩,rfl⟩
      exact ⟨rfl,c,by rw [mul_assoc];exact congrArg (3*·) hc.symm⟩
    · rintro ⟨hz,c,hc⟩
      rw [mul_assoc] at hc
      exact ⟨(r.1,2*(b:ℤ)*chi c),⟨c,Nat.eq_of_mul_eq_mul_left (by decide : 0 < 3)
        hc.symm,rfl⟩,Prod.ext rfl hz.symm⟩
  rw [← hi.ncard_image,him,equalCount]

theorem start_count {ps : List ℕ} (hi : independent ps) (hb : 0 < b) (ht : 0 < T)
    (hc : chi T ≠ 0) :
    (firstSet ps (b*T) (· = 2*(b:ℤ)*chi T)).ncard = equalCount ps.length (3*T) := by
  rw [first_count hi (by positivity),start_amplitude hb hc,start_class_count _ _ ht]

#print axioms start_count
end FieldTarget.CylinderThesis.Ellipse.Corners.Census
