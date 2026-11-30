import ScaledDottieTurns
import QuaternionPlaceLifts

/-! With a common spacer of length 35, the same word comparison vanishes
to increasing precision at one labeled place above 73 and stays a unit at the other. -/

namespace FieldTarget.QuaternionPlaceMatrices

open SuperZeta.Reciprocal

/-- The spacer makes the first exponent 36, so the unit residue 6 returns to 1 mod 73. -/
def spacedTurnGap {R : Type*} [CommRing R] (d : R) (r : ℕ) : R :=
  turnWordGap d (fun t ↦ if t then 1 else 0) (fun _ ↦ List.replicate 35 true) r

private theorem map_spacedTurnGap {R S : Type*} [CommRing R] [CommRing S]
    (f : R →+* S) (d : R) (r : ℕ) : f (spacedTurnGap d r) = spacedTurnGap (f d) r := by
  simp [spacedTurnGap, map_turnWordGap, apply_ite]

private theorem first_spacer_factor_divisible_at_73 {d : ℤ} (hd : (d : ZMod 73) = 6) :
    (73 : ℤ) ∣ 1 - d ^ 36 := by
  apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ 73).mp
  simp only [Int.cast_sub, Int.cast_one, Int.cast_pow, hd]
  decide +kernel

theorem spacedTurnGap_divisible_at_73 {d : ℤ} (hd : (d : ZMod 73) = 6) (r : ℕ) :
    (73 : ℤ) ^ r ∣ spacedTurnGap d r := by
  apply dvd_turnWordGap_of_constant_spacer
  simpa only [List.length_replicate] using first_spacer_factor_divisible_at_73 hd

def weightedTurnGap73 {R : Type*} [CommRing R] (d : R) (r : ℕ) : R :=
  let c : Bool → R := fun t ↦ if t then 1 else 0
  wordCurvature d (weightedTurnCurvature c) (binomialTurnWord 35 r true) -
    wordCurvature d (weightedTurnCurvature c) (binomialTurnWord 35 r false)

theorem weightedTurnGap73_eq {R : Type*} [CommRing R] (d : R) (r : ℕ) :
    weightedTurnGap73 d r = (1 - d ^ 36) ^ r := by
  simp [weightedTurnGap73, binomialTurnWord_curvature_gap]

private theorem spacedTurnGap_zero_base {R : Type*} [CommRing R] (r : ℕ) :
    spacedTurnGap (0 : R) r = 1 := by
  simp [spacedTurnGap, turnWordGap_product]

theorem spacedTurnGap_unit_at_73 {d : ℤ} (hd : (d : ZMod 73) = 0) (r : ℕ) :
    ((spacedTurnGap d r : ℤ) : ZMod 73) = 1 := by
  change (Int.castRingHom (ZMod 73)) (spacedTurnGap d r) = 1
  rw [map_spacedTurnGap, show (Int.castRingHom (ZMod 73)) d = 0 from hd]
  exact spacedTurnGap_zero_base r

/-- Both word constructions use the same labeled quaternion matrix
at every modulus 73^(n+1). -/
theorem turnWordGaps_at_compatible_73_places :
    ∃ root : ℕ → ℤ, root 0 = 27 ∧ ∀ n : ℕ,
      (73 : ℤ) ^ (n + 1) ∣ root (n + 1) - root n ∧
      let R := ZMod (73 ^ (n + 1))
      let mid := placeMatrix (root n : R) (quadraticPlane 3 8)
      let lower := ZMod.castHom (dvd_pow_self 73 (Nat.succ_ne_zero n)) (ZMod 73)
      (root n : R) ^ 2 = -1 ∧
        spacedTurnGap (mid 1 1) (n + 1) = 0 ∧
        lower (spacedTurnGap (mid 0 0) (n + 1)) = 1 ∧
        weightedTurnGap73 (mid 1 1) (n + 1) = 0 ∧
        lower (weightedTurnGap73 (mid 0 0) (n + 1)) = 1 := by
  obtain ⟨root, h0, hCompat⟩ := compatible_matrix_places_at_73
  have hmod : ∀ n, (root n : ZMod 73) = 27 := by
    intro n
    induction n with
    | zero => rw [h0]; norm_num
    | succ n ih =>
      have hd : (73 : ℤ) ∣ root (n + 1) - root n :=
        (dvd_pow_self _ (Nat.succ_ne_zero n)).trans (hCompat n).1
      apply Eq.trans ?_ ih
      apply (ZMod.intCast_eq_intCast_iff_dvd_sub (root (n + 1)) (root n) 73).2
      obtain ⟨k, hk⟩ := hd
      exact ⟨-k, by change root n - root (n + 1) = (73 : ℤ) * -k; linarith⟩
  refine ⟨root, h0, fun n ↦ ⟨(hCompat n).1, ?_⟩⟩
  obtain ⟨_, hRoot, _⟩ := (hCompat n).2
  let R := ZMod (73 ^ (n + 1))
  let lower := ZMod.castHom (dvd_pow_self 73 (Nat.succ_ne_zero n)) (ZMod 73)
  let d₁ : ℤ := 3 - root n * 8
  let d₀ : ℤ := 3 + root n * 8
  have h₁ : (d₁ : ZMod 73) = 6 := by
    dsimp [d₁]
    push_cast
    rw [hmod n]
    decide +kernel
  have h₀ : (d₀ : ZMod 73) = 0 := by
    dsimp [d₀]
    push_cast
    rw [hmod n]
    decide +kernel
  have hdiag₁ : (placeMatrix (root n : R) (quadraticPlane 3 8)) 1 1 =
      (Int.castRingHom R) d₁ := by
    simp [d₁, placeMatrix, quadraticPlane, sub_eq_add_neg]
  have hdiag₀ : lower ((placeMatrix (root n : R) (quadraticPlane 3 8)) 0 0) =
      (Int.castRingHom (ZMod 73)) d₀ := by
    change lower (3 + (root n : R) * 8) = (d₀ : ZMod 73)
    simp only [map_add, map_ofNat, map_mul, map_intCast, d₀, Int.cast_add, Int.cast_mul,
      Int.cast_ofNat]
  refine ⟨hRoot, ?_, ?_, ?_, ?_⟩
  · have hcast : ((spacedTurnGap d₁ (n + 1) : ℤ) : R) = 0 :=
      (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr
        (by exact_mod_cast spacedTurnGap_divisible_at_73 h₁ (n + 1))
    change spacedTurnGap ((placeMatrix (root n : R) (quadraticPlane 3 8)) 1 1) (n + 1) = 0
    rw [hdiag₁, ← map_spacedTurnGap]
    exact hcast
  · change lower (spacedTurnGap ((placeMatrix (root n : R) (quadraticPlane 3 8)) 0 0) (n + 1)) = 1
    rw [map_spacedTurnGap, hdiag₀, ← map_spacedTurnGap]
    exact spacedTurnGap_unit_at_73 h₀ (n + 1)
  · have hcast : (((1 - d₁ ^ 36) ^ (n + 1) : ℤ) : R) = 0 :=
      (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr
        (by exact_mod_cast pow_dvd_pow_of_dvd (first_spacer_factor_divisible_at_73 h₁) (n + 1))
    change weightedTurnGap73 ((placeMatrix (root n : R) (quadraticPlane 3 8)) 1 1) (n + 1) = 0
    rw [weightedTurnGap73_eq, hdiag₁]
    change (1 - (d₁ : R) ^ 36) ^ (n + 1) = 0
    simpa only [Int.cast_pow, Int.cast_sub, Int.cast_one] using hcast
  · change lower (weightedTurnGap73 ((placeMatrix (root n : R) (quadraticPlane 3 8)) 0 0)
      (n + 1)) = 1
    rw [weightedTurnGap73_eq, map_pow, map_sub, map_one, map_pow, hdiag₀,
      show (Int.castRingHom (ZMod 73)) d₀ = 0 from h₀]
    simp

theorem first_spacer_factor_mod_73_squared :
    let root : ZMod (73 ^ 2) := 4553
    root ^ 2 = -1 ∧ 1 - (3 - root * 8) ^ 36 = 73 * 33 := by
  decide +kernel

/-- An expanding complex base gives a matching lower bound for the size cost. -/
theorem spacedTurnGap_norm_lower {d : ℂ} (hd : 2 ≤ ‖d‖) (r : ℕ) :
    (1 / 2 : ℝ) ^ r * ‖d‖ ^ (36 * (2 ^ r - 1)) ≤ ‖spacedTurnGap d r‖ := by
  induction r with
  | zero => simp [spacedTurnGap, turnWordGap, turnWordPair, wordCurvature]
  | succ r ih =>
    let e := 36 * 2 ^ r
    let f := 36 * (2 ^ r - 1)
    have hRec : spacedTurnGap d (r + 1) = (1 - d ^ e) * spacedTurnGap d r := by
      unfold spacedTurnGap
      rw [turnWordGap_succ, turnWordPair_length_add_spacer, List.length_replicate]
    have he : e ≠ 0 := by dsimp [e]; positivity
    have hTwo : (2 : ℝ) ≤ ‖d‖ ^ e := hd.trans (le_self_pow₀ (by linarith) he)
    have hTri : ‖d‖ ^ e ≤ ‖1 - d ^ e‖ + 1 := by
      rw [← norm_pow]
      calc
        ‖d ^ e‖ = ‖(1 : ℂ) - (1 - d ^ e)‖ := by rw [sub_sub_cancel]
        _ ≤ _ := by simpa only [norm_one, add_comm] using norm_sub_le (1 : ℂ) (1 - d ^ e)
    have hTerm : (1 / 2 : ℝ) * ‖d‖ ^ e ≤ ‖1 - d ^ e‖ := by linarith
    have hIndex : 36 * (2 ^ (r + 1) - 1) = e + f := by
      dsimp [e, f]
      have hr : 1 ≤ (2 : ℕ) ^ r := one_le_pow₀ (by decide)
      rw [pow_succ]
      omega
    calc
      _ = ((1 / 2 : ℝ) * ‖d‖ ^ e) * ((1 / 2 : ℝ) ^ r * ‖d‖ ^ f) := by
        rw [hIndex, pow_add, pow_succ' (1 / 2 : ℝ)]
        ring
      _ ≤ ‖1 - d ^ e‖ * ‖spacedTurnGap d r‖ := mul_le_mul hTerm ih (by positivity) (norm_nonneg _)
      _ = _ := by rw [hRec, norm_mul]

#print axioms spacedTurnGap_divisible_at_73
#print axioms spacedTurnGap_unit_at_73
#print axioms weightedTurnGap73_eq
#print axioms turnWordGaps_at_compatible_73_places
#print axioms first_spacer_factor_mod_73_squared
#print axioms spacedTurnGap_norm_lower

end FieldTarget.QuaternionPlaceMatrices
