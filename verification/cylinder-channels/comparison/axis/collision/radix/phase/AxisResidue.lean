import AxisFejer

/-!
# Integer tests and simultaneous residues

Choose the coefficients directly from the finite box of residues modulo QD.
The Fourier sums vanish off the relations of the original integer matrix.
For short relations, the annihilator test also kills the target.
-/

noncomputable section
open Finset
open scoped Classical
namespace FieldTarget.AxisResidue
open AxisFejer

private lemma power (x : ℝ) (k : ℕ) : turn ((k:ℝ)*x) = turn x ^ k := by
  simp [turn, mul_assoc, Complex.exp_nat_mul]

private lemma add_all {J : Type} [Fintype J] (x : J → ℝ) :
    turn (∑ j, x j) = ∏ j, turn (x j) := by
  simpa only [turn, Complex.ofReal_sum, sum_mul] using
    Complex.exp_sum (univ : Finset J) (fun j => (x j:ℂ) * (2 * Real.pi * Complex.I))

/-- A nonzero character of the residue box has mean zero. -/
theorem cancel {L : ℕ} {b : ℤ} (h : |b| < (L:ℤ)) (ne : b ≠ 0) :
    ∑ k : Fin L, turn ((b:ℝ) / L) ^ k.val = 0 := by
  have hl : (0:ℝ) < L := by exact_mod_cast (abs_nonneg b).trans_lt h
  have hn : turn ((b:ℝ) / L) ≠ 1 := by
    intro bad
    obtain ⟨a, ha⟩ := turn_one bad
    have e : b = a * (L:ℤ) := by exact_mod_cast (div_eq_iff hl.ne').mp ha
    have n : a ≠ 0 := by intro ha0; apply ne; simpa [ha0] using e
    have big := Int.one_le_abs n
    rw [e, abs_mul, abs_of_nonneg (Int.natCast_nonneg L)] at h
    exact h.not_ge (le_mul_of_one_le_left (Int.natCast_nonneg L) big)
  apply (mul_eq_zero.mp _).resolve_right (sub_ne_zero.mpr hn)
  rw [Fin.sum_univ_eq_sum_range, geom_sum_mul, ← power, mul_div_cancel₀ _ hl.ne', turn_int,
    sub_self]

variable {I J : Type} [Fintype I] [Fintype J]

def angles (W : J → I → ℤ) (Y : I → ℤ) (D L : ℕ) (i : I) (c : J → Fin L) : ℝ :=
  ((D:ℝ) * Y i - ∑ j, ((c j).val:ℝ) * W j i) / L

private theorem product (W : J → I → ℤ) (Y : I → ℤ) (D L : ℕ) (k : I → ℤ) :
    (∑ c, turn (mode (angles W Y D L) k c)) =
      turn ((D:ℝ) * ((∑ i, k i * Y i:ℤ) : ℝ) / L) *
        ∏ j, ∑ a : Fin L, turn (((-(∑ i, k i * W j i):ℤ):ℝ)/L) ^ a.val := by
  rw [Fintype.prod_sum, mul_sum]
  refine sum_congr rfl fun c _ => ?_
  simp_rw [← power, ← add_all, ← turn_add]
  congr 1
  have den {U : Type} [Fintype U] (f : U → ℝ) :
      (∑ i, f i / L) = (∑ i, f i) / L := by simp only [div_eq_mul_inv, sum_mul]
  simp only [mode, angles, Int.cast_sum, Int.cast_neg, Int.cast_mul, ← mul_div_assoc,
    den, mul_sub, sum_sub_distrib, Finset.mul_sum, mul_neg, sum_neg_distrib]
  rw [sum_comm (s := (univ : Finset I)) (t := (univ : Finset J))]
  simp only [mul_left_comm (k _ : ℝ) (D:ℝ), mul_left_comm (k _ : ℝ) ((c _).val:ℝ)]
  ring

/-- Positive Fourier sums up to the scale allowed by the test. -/
theorem positive (W : J → I → ℤ) (Y : I → ℤ) {m L B : ℕ} (D : ℕ)
    (bound : ∀ j i, |W j i| ≤ B)
    (size : Fintype.card I * (3*m*B) < L)
    (test : ∀ k : I → ℤ, (∀ i, |k i| ≤ 3*(m:ℤ)) →
      (∀ j, ∑ i, k i * W j i = 0) → ∑ i, k i * Y i = 0) :
    Positive m (angles W Y D L) := by
  intro k hk
  rw [reading]
  simp only [Complex.ofReal_one, one_mul]
  rw [product]
  by_cases h : ∀ j, ∑ i, k i * W j i = 0
  · simp [test k hk h, h, ← Nat.cast_pow]
  push Not at h
  obtain ⟨j,hj⟩ := h
  have small : |-(∑ i, k i * W j i)| < (L:ℤ) := by
    rw [abs_neg]
    refine lt_of_le_of_lt (abs_sum_le_sum_abs ..) ?_
    have e := sum_le_sum (s := univ) (fun i _ => show |k i * W j i| ≤ 3*(m:ℤ)*B by
      rw [abs_mul]
      exact mul_le_mul (hk i) (bound j i) (abs_nonneg _) (by positivity))
    refine e.trans_lt ?_
    rw [sum_const, card_univ, nsmul_eq_mul]
    exact_mod_cast size
  rw [prod_eq_zero (mem_univ j) (cancel small (neg_ne_zero.mpr hj)), mul_zero]
  simp

/-- The sample is the coefficient vector itself, with no change of basis. -/
theorem simultaneous (W : J → I → ℤ) (Y : I → ℤ) {m Q D B : ℕ}
    (hm : 0 < m) (hq : 0 < Q) (hd : 0 < D) (bound : ∀ j i, |W j i| ≤ B)
    (size : Fintype.card I * (3*m*B) < Q*D)
    (width : (Fintype.card I:ℝ) ≤ (2 * (m:ℝ) * ((Q:ℝ)^2)⁻¹)^2)
    (test : ∀ k : I → ℤ, (∀ i, |k i| ≤ 3*(m:ℤ)) →
      (∀ j, ∑ i, k i * W j i = 0) → ∑ i, k i * Y i = 0) :
    ∃ c : J → ℤ, (∀ j, 0 ≤ c j ∧ c j < (Q:ℤ)*D) ∧ ∀ i, ∃ z : ℤ,
      |(Y i : ℝ) - (∑ j, (D:ℝ)⁻¹ * ((c j * W j i : ℤ) : ℝ)) - Q * (z : ℝ)| ≤
        (Q:ℝ)⁻¹ := by
  let : NeZero (Q*D) := ⟨(Nat.mul_pos hq hd).ne'⟩
  obtain ⟨c,h⟩ := rounding (positive W Y D bound size test) hm (by positivity) width
  refine ⟨fun j => ((c j).val:ℤ), fun j => ⟨by positivity, by dsimp; exact_mod_cast (c j).isLt⟩,
    fun i => ?_⟩
  obtain ⟨z,hz⟩ := h i
  refine ⟨z, ?_⟩
  have eq : (Y i : ℝ) - (∑ j, (D:ℝ)⁻¹ *
      ((((c j).val:ℤ) * W j i : ℤ) : ℝ)) - Q * (z:ℝ) =
        Q * (angles W Y D (Q*D) i c - (z:ℝ)) := by
    rw [← mul_sum, angles]
    push_cast
    field_simp
  rw [eq, abs_mul, abs_of_pos (by positivity : 0 < (Q:ℝ))]
  exact (mul_le_mul_of_nonneg_left hz (by positivity : (0:ℝ) ≤ Q)).trans_eq (by field_simp)

/-- For every positive width the mask test needs at most (2A+3)w bits of
amplitude and the output coefficients lie below 2^((2A+9)w). -/
theorem dyadic (A w : ℕ) (hw : 0 < w) (card : Fintype.card I = 2 ^ (4*w))
    (W : J → I → ℤ) (Y : I → ℤ) (hB : ∀ j i, |W j i| ≤ 2 ^ (2*w))
    (test : ∀ f : I → ℤ, (∀ i, |(f i : ℝ)| ≤ 2 ^ ((2*A+3)*w)) →
      (∀ j, ∑ i, (f i : ℝ) * W j i = 0) → ∑ i, (f i : ℝ) * Y i = 0) :
    ∃ c : J → ℤ, (∀ j, |c j| ≤ 2 ^ ((2*A+9)*w)) ∧ ∀ i, ∃ z : ℤ,
      |(Y i : ℝ) - (∑ j, (2:ℝ) ^ (-(((A+9)*w : ℕ):ℤ)) * ((c j * W j i : ℤ) : ℝ))
        - 2 ^ (A*w) * (z : ℝ)| ≤ ((2:ℝ) ^ (A*w))⁻¹ := by
  let m : ℕ := 2 ^ ((2*A+2)*w-1)
  have mp : 0 < m := by unfold m; positivity
  have h₂ : 2*m = 2^((2*A+2)*w) := by
    rw [show (2*A+2)*w = ((2*A+2)*w-1)+1 by
      have := Nat.mul_le_mul_right w (show 1 ≤ 2*A+2 by omega)
      omega, pow_succ]
    exact Nat.mul_comm _ _
  have h₃ : 3*m < 2^((2*A+3)*w) := by
    have room : (2*A+2)*w+1 ≤ (2*A+3)*w := by simp only [add_mul]; omega
    have g := Nat.pow_le_pow_right (by decide : 0 < 2) room
    rw [pow_succ, ← h₂] at g
    omega
  have size : Fintype.card I * (3*m*2^(2*w)) < 2^(A*w) * 2^((A+9)*w) := by
    rw [card, ← pow_add, show A*w+(A+9)*w = 4*w+((2*A+3)*w+2*w) by ring,
      pow_add, pow_add]
    exact Nat.mul_lt_mul_of_pos_left (Nat.mul_lt_mul_of_pos_right h₃ (by positivity))
      (by positivity)
  have scale : (2:ℝ) * m = 2^(2*w) * (2^(A*w))^2 := by
    rw [← pow_mul, ← pow_add, show 2*w+A*w*2 = (2*A+2)*w by ring]
    exact_mod_cast h₂
  have width : (Fintype.card I:ℝ) ≤ (2 * (m:ℝ) * (((2^(A*w):ℕ):ℝ)^2)⁻¹)^2 := by
    rw [card, scale]
    push_cast
    rw [mul_inv_cancel_right₀ (by positivity), ← pow_mul]
    exact le_of_eq (by congr 1; ring)
  obtain ⟨c,hc,h⟩ := simultaneous W Y mp (by positivity) (by positivity)
    (fun j i => by exact_mod_cast hB j i) size width (by
      intro f hf ha
      have hh (i) : |(f i:ℝ)| ≤ 2^((2*A+3)*w) := by
        have h₄ : |f i| ≤ 2^((2*A+3)*w) := (hf i).trans (by exact_mod_cast h₃.le)
        exact_mod_cast h₄
      exact_mod_cast test f hh (fun j => by exact_mod_cast ha j))
  refine ⟨c, fun j => ?_, fun i => ?_⟩
  · rw [abs_of_nonneg (hc j).1, show (2*A+9)*w = A*w + (A+9)*w by ring, pow_add]
    exact_mod_cast (hc j).2.le
  · simpa only [Int.cast_mul, Nat.cast_pow, Nat.cast_ofNat, zpow_neg, zpow_natCast] using h i

end FieldTarget.AxisResidue

#print axioms FieldTarget.AxisResidue.cancel
#print axioms FieldTarget.AxisResidue.positive
#print axioms FieldTarget.AxisResidue.simultaneous
#print axioms FieldTarget.AxisResidue.dyadic
