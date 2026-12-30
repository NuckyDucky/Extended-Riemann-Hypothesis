import Mathlib

/-! # Propagation of endpoint and knot bounds
The bounding function lies above its chords on the interval.
The function being estimated need only lie below chords on gaps.
-/

namespace PrimeOrb.KnotCover

/-- The square root lies above its chords, in an unnormalised form. -/
theorem sqrt_chord {u x v : ℝ} (hu : 0 ≤ u) (hux : u ≤ x) (hxv : x ≤ v) :
    (v-x)*Real.sqrt u + (x-u)*Real.sqrt v ≤ (v-u)*Real.sqrt x := by
  have hx := hu.trans hux
  rcases hx.eq_or_lt with h | h
  · have eq : u = x := le_antisymm hux (h.symm.le.trans hu)
    rw [eq]
    simp
  have tangent (a : ℝ) (ha : 0 ≤ a) :
      2 * Real.sqrt x * Real.sqrt a ≤ x + a := by
    nlinarith only [sq_nonneg (Real.sqrt x - Real.sqrt a), Real.sq_sqrt hx, Real.sq_sqrt ha]
  have p := mul_le_mul_of_nonneg_left (tangent u hu) (sub_nonneg.mpr hxv)
  have q := mul_le_mul_of_nonneg_left (tangent v (hx.trans hxv)) (sub_nonneg.mpr hux)
  apply le_of_mul_le_mul_left _ (show 0 < 2 * Real.sqrt x by positivity)
  linarith only [p, q, congrArg (fun t : ℝ => (v-u)*t) (Real.sq_sqrt hx)]

/-- A finite set of knots suffices for any upper envelope above its chords. -/
theorem transfer_chord (K : Finset ℝ) (F G : ℝ → ℝ) (L R : ℝ)
    (left : F L ≤ G L) (right : F R ≤ G R)
    (knots : ∀ y ∈ K, y ∈ Set.Icc L R → F y ≤ G y)
    (chord : ∀ u x v : ℝ, L ≤ u → u ≤ x → x ≤ v → v ≤ R →
      (∀ b ∈ K, ¬(u < b ∧ b < v)) → (v-u)*F x ≤ (v-x)*F u + (x-u)*F v)
    (upper : ∀ u x v : ℝ, L ≤ u → u ≤ x → x ≤ v → v ≤ R →
      (v-x)*G u + (x-u)*G v ≤ (v-u)*G x) :
    ∀ x ∈ Set.Icc L R, F x ≤ G x := by
  intro x hx
  let T := insert L (insert R K)
  let U := T.filter (fun z => z ≤ x)
  let V := T.filter (fun z => x ≤ z)
  have ha : L ∈ U := Finset.mem_filter.mpr ⟨by simp [T], hx.1⟩
  have hb : R ∈ V := Finset.mem_filter.mpr ⟨by simp [T], hx.2⟩
  let u := U.max' ⟨L,ha⟩
  let v := V.min' ⟨R,hb⟩
  have hu : u ∈ T ∧ u ≤ x := Finset.mem_filter.mp (U.max'_mem ⟨L,ha⟩)
  have hv : v ∈ T ∧ x ≤ v := Finset.mem_filter.mp (V.min'_mem ⟨R,hb⟩)
  have hlu : L ≤ u := U.le_max' L ha
  have hvr : v ≤ R := V.min'_le R hb
  have gap : ∀ b ∈ K, ¬(u < b ∧ b < v) := by
    intro b hbk h
    have hbt : b ∈ T := Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hbk)
    rcases le_total b x with e|e
    · exact h.1.not_ge (U.le_max' b (Finset.mem_filter.mpr ⟨hbt,e⟩))
    · exact h.2.not_ge (V.min'_le b (Finset.mem_filter.mpr ⟨hbt,e⟩))
  have bound (y : ℝ) (hy : y ∈ T) (h : y ∈ Set.Icc L R) : F y ≤ G y := by
    simp only [T, Finset.mem_insert] at hy
    rcases hy with rfl | rfl | hk
    · exact left
    · exact right
    · exact knots y hk h
  have a := bound u hu.1 ⟨hlu, hu.2.trans hx.2⟩
  have b := bound v hv.1 ⟨hx.1.trans hv.2, hvr⟩
  rcases hu.2.eq_or_lt with e|e
  · exact e ▸ a
  apply le_of_mul_le_mul_left _ (sub_pos.mpr (e.trans_le hv.2))
  exact (chord u x v hlu hu.2 hv.2 hvr gap).trans
    ((add_le_add (mul_le_mul_of_nonneg_left a (sub_nonneg.mpr hv.2))
      (mul_le_mul_of_nonneg_left b (sub_nonneg.mpr hu.2))).trans
        (upper u x v hlu hu.2 hv.2 hvr))

/-- The linear coefficient has arbitrary sign. -/
theorem transfer (K : Finset ℝ) (F : ℝ → ℝ) (L R κ M : ℝ)
    (hL : 0 ≤ L) (hLR : L ≤ R) (hM : 0 ≤ M)
    (left : F L ≤ κ * L + M * Real.sqrt L)
    (right : F R ≤ κ * R + M * Real.sqrt R)
    (knots : ∀ y ∈ K, y ∈ Set.Icc L R → F y ≤ κ * y + M * Real.sqrt y)
    (chord : ∀ u x v : ℝ, L ≤ u → u ≤ x → x ≤ v → v ≤ R →
      (∀ b ∈ K, ¬(u < b ∧ b < v)) → (v-u)*F x ≤ (v-x)*F u + (x-u)*F v) :
    ∀ x ∈ Set.Icc L R, F x ≤ κ * x + M * Real.sqrt x := by
  rcases hLR.eq_or_lt with e|_
  · intro x hx
    rw [le_antisymm (hx.2.trans e.symm.le) hx.1]
    exact left
  refine transfer_chord K F (fun y => κ * y + M * Real.sqrt y) L R left right knots chord ?_
  intro u x v hlu hux hxv _
  linarith only [mul_le_mul_of_nonneg_left (sqrt_chord (hL.trans hlu) hux hxv) hM]

end PrimeOrb.KnotCover

#print axioms PrimeOrb.KnotCover.sqrt_chord
#print axioms PrimeOrb.KnotCover.transfer_chord
#print axioms PrimeOrb.KnotCover.transfer
