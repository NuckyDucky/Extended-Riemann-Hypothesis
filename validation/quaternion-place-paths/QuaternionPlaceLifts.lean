import QuaternionPlaceMatrices
import Mathlib.Algebra.Field.ZMod
import Mathlib.Tactic.FieldSimp

/-! A chosen split-place residue can be extended coherently through all
prime-power layers. The same matrix formulas recover the quaternion at every
layer. -/

namespace FieldTarget.QuaternionPlaceMatrices

theorem lift_square_root_neg_one {p n : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (hn : n ≠ 0)
    {r : ℤ} (hr : (p : ℤ) ^ n ∣ r ^ 2 + 1) :
    ∃ s : ℤ, (p : ℤ) ^ n ∣ s - r ∧ (p : ℤ) ^ (n + 1) ∣ s ^ 2 + 1 := by
  let _ : Fact p.Prime := ⟨hp⟩
  have hpow : (p : ℤ) ∣ (p : ℤ) ^ n := dvd_pow_self _ hn
  have hroot : (r : ZMod p) ^ 2 + 1 = 0 := by
    simpa using (ZMod.intCast_zmod_eq_zero_iff_dvd (r ^ 2 + 1) p).mpr (hpow.trans hr)
  have hr0 : (r : ZMod p) ≠ 0 := by
    intro h
    simp [h] at hroot
  have htwo : (2 : ZMod p) ≠ 0 := by
    intro h
    have hdr : (p : ℤ) ∣ (2 : ℤ) := (ZMod.intCast_zmod_eq_zero_iff_dvd 2 p).mp (by simpa using h)
    exact hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp (by exact_mod_cast hdr))
  have hden : (2 : ZMod p) * r ≠ 0 := mul_ne_zero htwo hr0
  obtain ⟨A, hA⟩ := hr
  let digit : ZMod p := -(A : ZMod p) / (2 * r)
  let t : ℤ := digit.val
  have ht : (t : ZMod p) = digit := by simp [t]
  have hDigit : (A : ZMod p) + 2 * r * (t : ZMod p) = 0 := by
    rw [ht]
    dsimp [digit]
    field_simp [hden]
    ring
  have hd : (p : ℤ) ∣ A + 2 * r * t := by
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp
    simpa using hDigit
  have hnext : (p : ℤ) ∣ A + 2 * r * t + (p : ℤ) ^ n * t ^ 2 :=
    dvd_add hd (dvd_mul_of_dvd_left hpow _)
  refine ⟨r + (p : ℤ) ^ n * t, ⟨t, by ring⟩, ?_⟩
  obtain ⟨b, hb⟩ := hnext
  refine ⟨b, ?_⟩
  rw [pow_succ (p : ℤ) n]
  linear_combination hA + (p : ℤ) ^ n * hb

theorem compatible_square_roots_neg_one {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (r₀ : ℤ)
    (hr : (p : ℤ) ∣ r₀ ^ 2 + 1) :
    ∃ r : ℕ → ℤ, r 0 = r₀ ∧ ∀ n : ℕ,
      (p : ℤ) ^ (n + 1) ∣ r n ^ 2 + 1 ∧ (p : ℤ) ^ (n + 1) ∣ r (n + 1) - r n := by
  let Root (n : ℕ) := {r : ℤ // (p : ℤ) ^ (n + 1) ∣ r ^ 2 + 1}
  let step (n : ℕ) (x : Root n) : Root (n + 1) :=
    let next := lift_square_root_neg_one hp hp2 (Nat.succ_ne_zero n) x.property
    ⟨next.choose, next.choose_spec.2⟩
  let roots : (n : ℕ) → Root n := Nat.rec (motive := Root) ⟨r₀, by simpa using hr⟩ step
  refine ⟨fun n ↦ (roots n).val, rfl, fun n ↦ ⟨(roots n).property, ?_⟩⟩
  exact (lift_square_root_neg_one hp hp2 (Nat.succ_ne_zero n) (roots n).property).choose_spec.1

theorem compatible_matrix_places_at_73 :
    ∃ r : ℕ → ℤ, r 0 = 27 ∧ ∀ n : ℕ,
      (73 : ℤ) ^ (n + 1) ∣ r (n + 1) - r n ∧
      ∃ half : ZMod (73 ^ (n + 1)),
        (r n : ZMod (73 ^ (n + 1))) ^ 2 = -1 ∧ 2 * half = 1 := by
  have hp : Nat.Prime 73 := by decide +kernel
  obtain ⟨r, hr, h⟩ := compatible_square_roots_neg_one hp (by decide) 27 (by decide +kernel)
  refine ⟨r, hr, fun n ↦ ⟨(h n).2, ?_⟩⟩
  have hroot := (ZMod.intCast_zmod_eq_zero_iff_dvd (r n ^ 2 + 1) (73 ^ (n + 1))).mpr (by
    push_cast
    exact (h n).1)
  have hd : IsUnit (2 : ZMod (73 ^ (n + 1))) :=
    (ZMod.isUnit_natCast_iff_not_dvd_pow (a := 2) hp (Nat.succ_pos n)).mpr (by decide +kernel)
  obtain ⟨u, hu⟩ := hd
  refine ⟨↑u⁻¹, ?_, ?_⟩
  · apply eq_neg_of_add_eq_zero_left
    simpa using hroot
  · rw [← hu]
    exact u.mul_inv

private theorem isUnit_of_reduction_ne_zero {p n : ℕ} (hp : p.Prime) (hn : n ≠ 0)
    (x : ZMod (p ^ n)) (hx : ZMod.castHom (dvd_pow_self p hn) (ZMod p) x ≠ 0) :
    IsUnit x := by
  let _ : NeZero (p ^ n) := ⟨pow_ne_zero _ hp.ne_zero⟩
  rw [← ZMod.natCast_zmod_val x, ZMod.isUnit_natCast_iff_not_dvd_pow hp (Nat.pos_of_ne_zero hn)]
  intro hdiv
  apply hx
  rw [← ZMod.natCast_zmod_val x, map_natCast]
  exact (CharP.cast_eq_zero_iff (ZMod p) p x.val).2 hdiv

/-- At every depth the two Gaussian places have opposite diagonal coordinates,
with the uniformizer coordinate equal to 73 times a unit. -/
theorem compatible_place_matrices_all_depths :
    ∃ r : ℕ → ℤ, r 0 = 27 ∧ ∀ n : ℕ,
      (73 : ℤ) ^ (n + 1) ∣ r (n + 1) - r n ∧
      ∃ (half : ZMod (73 ^ (n + 1))) (u : (ZMod (73 ^ (n + 1)))ˣ),
        (r n : ZMod (73 ^ (n + 1))) ^ 2 = -1 ∧ 2 * half = 1 ∧
        placeMatrix (r n : ZMod (73 ^ (n + 1))) (quadraticPlane 3 8) =
          !![(73 : ZMod (73 ^ (n + 1))) * (↑u⁻¹ : ZMod (73 ^ (n + 1))), 0; 0, ↑u] ∧
        placeMatrix (r n : ZMod (73 ^ (n + 1))) (quadraticPlane 3 (-8)) =
          !![↑u, 0; 0, (73 : ZMod (73 ^ (n + 1))) * (↑u⁻¹ : ZMod (73 ^ (n + 1)))] := by
  obtain ⟨r, hr, h⟩ := compatible_matrix_places_at_73
  have hmod : ∀ n, (r n : ZMod 73) = 27 := by
    intro n
    induction n with
    | zero => rw [hr]; norm_num
    | succ n ih =>
      have hd : (73 : ℤ) ∣ r (n + 1) - r n :=
        (dvd_pow_self _ (Nat.succ_ne_zero n)).trans (h n).1
      apply Eq.trans ?_ ih
      apply (ZMod.intCast_eq_intCast_iff_dvd_sub (r (n + 1)) (r n) 73).2
      obtain ⟨k, hk⟩ := hd
      exact ⟨-k, by change r n - r (n + 1) = (73 : ℤ) * -k; linarith⟩
  refine ⟨r, hr, fun n ↦ ⟨(h n).1, ?_⟩⟩
  obtain ⟨half, hroot, hhalf⟩ := (h n).2
  let R := ZMod (73 ^ (n + 1))
  let lower := ZMod.castHom (dvd_pow_self 73 (Nat.succ_ne_zero n)) (ZMod 73)
  have hred : lower (3 - (r n : R) * 8) = 6 := by
    change ZMod.castHom _ (ZMod 73) (3 - (r n : R) * 8) = 6
    simp only [map_sub, map_mul, map_ofNat, map_intCast]
    rw [hmod n]
    decide +kernel
  have hunit : IsUnit (3 - (r n : R) * 8) :=
    isUnit_of_reduction_ne_zero (by decide +kernel) (Nat.succ_ne_zero n) _
      (hred ▸ (by decide +kernel : (6 : ZMod 73) ≠ 0))
  obtain ⟨u, hu⟩ := hunit
  have hmul : (3 + (r n : R) * 8) * (u : R) = 73 := by
    rw [hu]
    linear_combination -64 * hroot
  have hfactor : 3 + (r n : R) * 8 = 73 * (↑u⁻¹ : R) := by
    rw [← hmul, mul_assoc, u.mul_inv, mul_one]
  refine ⟨half, u, hroot, hhalf, ?_, ?_⟩
  · simp [placeMatrix, quadraticPlane, hfactor, ← hu]
  · have hm : 3 + -((r n : R) * 8) = (u : R) := by rw [← sub_eq_add_neg, hu]
    simp [placeMatrix, quadraticPlane, hfactor, hm]

#print axioms lift_square_root_neg_one
#print axioms compatible_square_roots_neg_one
#print axioms compatible_matrix_places_at_73
#print axioms compatible_place_matrices_all_depths

end FieldTarget.QuaternionPlaceMatrices
