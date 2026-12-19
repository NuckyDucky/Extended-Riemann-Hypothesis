import HelixSlot

/-! An explicit dictionary for all three residual signs. A grid is
reconstructed using a run vector, plus a marked slot when needed. -/
noncomputable section
namespace FieldTarget.CylinderThesis.Ellipse.Corners.Census.Spelling
variable {ps : List ℕ} {d k N : ℕ}

theorem neutral_class (d k : ℕ) :
    subsetMarks d (2*3^(k+1)) (· = 0) = fixedClass d (2*3^k) 3 := by
  ext r
  change r ∈ quiet d (2*3^(k+1)) ↔ _
  rw [quiet_iff (by positivity),show 2*3^(k+1) = 3*(2*3^k) by rw [pow_succ];ring]
  constructor
  · rintro ⟨hz,b,h⟩
    rw [mul_assoc] at h
    exact ⟨b,(Nat.eq_of_mul_eq_mul_left (by decide : 0 < 3) h).symm,
      by rw [hz,show chi 3 = 0 by decide,mul_zero]⟩
  · rintro ⟨b,hb,he⟩
    exact ⟨by rw [he,show chi 3 = 0 by decide,mul_zero],b,
      by rw [mul_assoc,hb]⟩

theorem draw_bij (hi : independent ps) (hN : 0 < N) (P : ℤ → Prop) :
    Set.BijOn (draw N) (subsetMarks ps.length N P) (shade ps N P) := by
  rw [shade_image hi hN]
  exact ((marks_injective hi hN).mono (show subsetMarks ps.length N P ⊆ marks ps.length N
    from fun _ h => h.1)).bijOn_image

def encodeNegative (k : ℕ) : Runs d → GridRead d :=
  draw (2*3^k) ∘ storeClass 2 ∘ powers

def encodePositive (k : ℕ) : Fin (d+1) × Runs d → GridRead d :=
  draw (2*3^k) ∘ storeClass 1 ∘ amplify

def encodeNeutral (k : ℕ) : Fin (d+1) × Runs d → GridRead d :=
  draw (2*3^(k+1)) ∘ storeClass 3 ∘ amplify

theorem diamonds (hi : independent ps) (k : ℕ) :
    Set.BijOn (encodeNegative k) (runs ps.length k) (shade ps (2*3^k) (· < 0)) := by
  have h := draw_bij hi (by positivity : 0 < 2*3^k) (· < 0)
  rw [colored_neg] at h
  exact h.comp ((store_bij _ (by positivity)).comp pack)

theorem circles (hi : independent ps) (k : ℕ) :
    Set.BijOn (encodePositive k) (labels ps.length k) (shade ps (2*3^k) (0 < ·)) := by
  have h := draw_bij hi (by positivity : 0 < 2*3^k) (0 < ·)
  rw [colored_pos] at h
  exact h.comp ((store_bij _ (by positivity)).comp pack_twice)

theorem squares (hi : independent ps) (k : ℕ) :
    Set.BijOn (encodeNeutral k) (labels ps.length k) (silent ps (2*3^(k+1))) := by
  have h := draw_bij hi (by positivity : 0 < 2*3^(k+1)) (· = 0)
  rw [neutral_class,zero_shade hi (by positivity)] at h
  exact h.comp ((store_bij _ (by positivity)).comp pack_twice)

theorem no_squares (hi : independent ps) :
    silent ps 2 = ∅ := by
  rw [silent_image hi (by decide)]
  have he : quiet ps.length 2 = ∅ := by
    rw [Set.eq_empty_iff_forall_notMem]
    intro r hr
    have ht := ((quiet_iff (by decide : 0 < 2) r).mp hr).2
    exact (by decide : ¬3 ∣ 2) ((dvd_mul_right _ _).trans ht)
  rw [he,Set.image_empty]

#print axioms diamonds
#print axioms circles
#print axioms squares
#print axioms no_squares
end FieldTarget.CylinderThesis.Ellipse.Corners.Census.Spelling
