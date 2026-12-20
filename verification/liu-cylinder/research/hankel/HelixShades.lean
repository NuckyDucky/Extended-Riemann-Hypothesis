import HelixShade

/-! At height 4·3^k the residual sign gives two nonzero classes.
For each class, erasing the color identifies it bijectively with
the permanently equal patterns at another height. -/
noncomputable section
namespace FieldTarget.CylinderThesis.Ellipse.Corners.Census
variable {d k n : ℕ}

def fixedClass (d n c : ℕ) : Set (Mark d) :=
  {r | ∃ b : ℕ, weight r.1 * b = n ∧ r.2 = 2*(b:ℤ)*chi c}

def eraseColor (r : Mark d) : Mark d := (r.1,0)

theorem class_count (c : ℕ) (hn : 0 < n) :
    (fixedClass d n c).ncard = equalCount d (3*n) := by
  have hi : Set.InjOn eraseColor (fixedClass d n c) := by
    rintro ⟨x,p⟩ ⟨b,hb,rfl⟩ ⟨y,q⟩ ⟨a,ha,rfl⟩ he
    have heq : x = y := congrArg Prod.fst he
    subst y
    change weight x * b = n at hb
    change weight x * a = n at ha
    have hp : 0 < weight x := Nat.pos_of_mul_pos_right (hb.symm ▸ hn)
    have := Nat.eq_of_mul_eq_mul_left hp (hb.trans ha.symm)
    rw [this]
  have him : eraseColor '' fixedClass d n c = quiet d (3*n) := by
    ext r
    rw [quiet_iff (by positivity)]
    constructor
    · rintro ⟨s,⟨b,hb,_⟩,rfl⟩
      exact ⟨rfl,b,by rw [mul_assoc];exact congrArg (3*·) hb.symm⟩
    · rintro ⟨hz,hd⟩
      obtain ⟨b,hb⟩ := hd
      rw [mul_assoc] at hb
      exact ⟨(r.1,2*(b:ℤ)*chi c),⟨b,Nat.eq_of_mul_eq_mul_left (by decide : 0 < 3)
        hb.symm,rfl⟩,Prod.ext rfl hz.symm⟩
  rw [← hi.ncard_image,him,equalCount]

theorem color_options {c : ℕ} (hd : c ∣ 2*3^k) (hc : chi c ≠ 0) :
    c = 1 ∨ c = 2 := by
  have ht : ¬3 ∣ c := mt (chi_zero c).mpr hc
  have h := (Nat.prime_three.coprime_iff_not_dvd.mpr ht).symm.pow_right k
  exact (Nat.dvd_prime Nat.prime_two).mp (h.dvd_of_dvd_mul_right hd)

theorem colored_pos (d k : ℕ) :
    subsetMarks d (2*3^k) (0 < ·) = fixedClass d (2*3^k) 1 := by
  ext r
  constructor
  · rintro ⟨⟨b,c,h,hd⟩,hp⟩
    have hg : c ∣ 2*3^k := h ▸ dvd_mul_left _ _
    have hc : chi c ≠ 0 := by intro he;rw [hd,he,mul_zero] at hp;omega
    rcases color_options hg hc with rfl|rfl
    · exact ⟨b,by simpa using h,hd⟩
    · rw [hd,show chi 2 = -1 by decide] at hp
      omega
  · rintro ⟨b,h,hd⟩
    have hb : 0 < b := Nat.pos_of_mul_pos_left
      (show 0 < weight r.1 * b by rw [h];positivity)
    exact ⟨⟨b,1,by simpa using h,hd⟩,by rw [hd,show chi 1 = 1 by decide];positivity⟩

theorem colored_neg (d k : ℕ) :
    subsetMarks d (2*3^k) (· < 0) = fixedClass d (3^k) 2 := by
  ext r
  constructor
  · rintro ⟨⟨b,c,h,hd⟩,hp⟩
    have hg : c ∣ 2*3^k := h ▸ dvd_mul_left _ _
    have hc : chi c ≠ 0 := by intro he;rw [hd,he,mul_zero] at hp;omega
    rcases color_options hg hc with rfl|rfl
    · rw [hd,show chi 1 = 1 by decide] at hp
      omega
    · exact ⟨b,by omega,hd⟩
  · rintro ⟨b,h,hd⟩
    have hb : 0 < b := Nat.pos_of_mul_pos_left
      (show 0 < weight r.1 * b by rw [h];positivity)
    exact ⟨⟨b,2,by rw [h,mul_comm],hd⟩,by rw [hd,show chi 2 = -1 by decide];omega⟩

theorem positive_count {ps : List ℕ} (hi : independent ps) (k : ℕ) :
    (shade ps (2*3^k) (0 < ·)).ncard = (ps.length+1) * bin ps.length k := by
  rw [shade_count hi (by positivity),colored_pos,class_count _ (by positivity),
    show 3*(2*3^k) = 2*3^(k+1) by rw [pow_succ];ring,quiet_six,lag]

theorem negative_count {ps : List ℕ} (hi : independent ps) (k : ℕ) :
    (shade ps (2*3^k) (· < 0)).ncard = bin ps.length k := by
  rw [shade_count hi (by positivity),colored_neg,class_count _ (by positivity),
    show 3*3^k = 3^(k+1) by rw [pow_succ,mul_comm],quiet_three,lag]

#print axioms class_count
#print axioms colored_pos
#print axioms colored_neg
#print axioms positive_count
#print axioms negative_count
end FieldTarget.CylinderThesis.Ellipse.Corners.Census
