import TriadCubes

/-!
Exactly one of the two forms has a rational squared color. This
argument is about the two forms themselves and does not need a
classification of primes by either form.
-/
namespace FieldTarget.CylinderThesis.ThreeForms

private theorem modNine : ∀ a b : ZMod 9, a^3 - 6*a*b^2 - 3*b^3 = 0 →
    3*a = 0 ∧ 3*b = 0 := by decide +kernel

theorem base_no_root (r : ℚ) : base r ≠ 0 := by
  intro hr
  have hb : (r.den : ℚ) ≠ 0 := by exact_mod_cast r.den_ne_zero
  have he : r.num^3 - 6*r.num*(r.den:ℤ)^2 - 3*(r.den:ℤ)^3 = 0 := by
    have h : (r.num:ℚ)^3 - 6*(r.num:ℚ)*(r.den:ℚ)^2 - 3*(r.den:ℚ)^3 = 0 := by
      have hz : base ((r.num:ℚ)/r.den) = 0 := by rwa [Rat.num_div_den]
      unfold base at hz
      field_simp at hz
      linarith only [hz]
    exact_mod_cast h
  have h₁ : (r.num:ZMod 9)^3 - 6*(r.num:ZMod 9)*(r.den:ZMod 9)^2 - 3*(r.den:ZMod 9)^3 = 0 := by
    simpa using congrArg (fun i : ℤ => (i:ZMod 9)) he
  obtain ⟨ha,hb'⟩ := modNine _ _ h₁
  have hd (x : ℤ) (h : 3*(x:ZMod 9) = 0) : 3 ∣ x := by
    have hm := (ZMod.intCast_zmod_eq_zero_iff_dvd (3*x) 9).mp (by simpa using h)
    norm_num at hm
    omega
  have hnum : 3 ∣ r.num.natAbs := Int.natCast_dvd_natCast.mp (Int.dvd_natAbs.mpr (hd _ ha))
  have hden : 3 ∣ r.den := Int.natCast_dvd_natCast.mp (hd _ (by simpa using hb'))
  have ht := Nat.dvd_gcd hnum hden
  rw [r.reduced.gcd_eq_one] at ht
  norm_num at ht

theorem B_nonzero {x y : ℚ} (hxy : x ≠ 0 ∨ y ≠ 0) : turnB x y ≠ 0 := by
  intro h0
  by_cases h : y = 0
  · subst y
    simp [turnB] at h0
    simp [h0] at hxy
  · apply base_no_root (-(x+y)/y)
    unfold turnB at h0
    unfold base
    field_simp
    linarith only [h0]

theorem turn_no_trace {x y : ℚ} (hxy : x ≠ 0 ∨ y ≠ 0) (t : ℚ) :
    tr (turn x y) (turnA x y) t ≠ 0 := by
  intro ht
  have hb := B_nonzero hxy
  apply base_no_root (back x y t / turnB x y)
  unfold base
  field_simp
  linarith only [back_cubic x y t ht]

theorem turn_no_rational_color {x y : ℚ} (hxy : x ≠ 0 ∨ y ≠ 0) (X : ℚ) :
    ink (turn x y) (turnA x y) X ≠ 0 := by
  intro hroot
  unfold ink at hroot
  have ha : turnA x y ≠ 0 := by
    intro he
    exact turn_no_trace hxy 0 (by simp [tr,he])
  have hn : X-3*turn x y ≠ 0 := by
    intro he
    rw [he] at hroot
    apply ha
    nlinarith only [hroot]
  let t := turnA x y / (X-3*turn x y)
  have ht : t^2 = X := by
    unfold t
    rw [div_pow, div_eq_iff (pow_ne_zero _ hn)]
    linarith only [hroot]
  apply turn_no_trace hxy t
  rw [tr, pow_succ,ht]
  exact sub_eq_zero.mpr (by
    rw [mul_comm X t, show 3*turn x y*t = t*(3*turn x y) by ring,← mul_sub]
    exact div_mul_cancel₀ _ hn)

theorem dichotomy (x y : ℚ) (hxy : x ≠ 0 ∨ y ≠ 0) :
    (∃ X : ℚ, ink (split x y) (splitA x y) X = 0) ∧
    (¬∃ X : ℚ, ink (turn x y) (turnA x y) X = 0) :=
  ⟨⟨_,split_ink x y⟩,fun ⟨X,hX⟩ => turn_no_rational_color hxy X hX⟩

#print axioms dichotomy
#print axioms turn_ink
end FieldTarget.CylinderThesis.ThreeForms
