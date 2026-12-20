import TurnResolvent

/-!
A finite change of width for the split-prime tent. At a full turn the
original quaternion loop reads the signed sum with a positive factor 56.
These are identities for arbitrary weights. No limiting assertion occurs.
-/
noncomputable section
namespace FieldTarget.CylinderThesis.TurnWidth

open Finset TurnPulse TurnResolvent TurnStack
open FieldTarget.Spire.Second PrimeHorn.Planimeter

/-- Unnormalized centered observation. Here a is the current affine
    reference value, b its increment in one forward step. -/
def level (S : Finset ℕ) (w : ℕ → ℝ) (h a : ℝ) :=
  (∑ p ∈ S, w p * max 0 (h^2/(p:ℝ)-1)) - a*h^2

theorem hinge {q : ℝ} (hq : 0 < q) (h x : ℝ) :
    q^2 * max 0 ((h/q)^2 / x - 1) = max 0 (h^2 / x - q^2) := by
  have he : q^2 * ((h/q)^2 / x - 1) = h^2 / x - q^2 := by
    rw [mul_sub, mul_one, ← mul_div_assoc, show q^2 * (h/q)^2 = h^2 by field_simp]
  rcases le_total ((h/q)^2 / x - 1) 0 with ha | ha
  · rw [max_eq_left ha, mul_zero, ← he,
        max_eq_left (mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) ha)]
  · rw [max_eq_right ha, ← he,
        max_eq_right (mul_nonneg (sq_nonneg _) ha)]

/-- The saturated cap has a second interpretation as a difference of levels. -/
theorem increment (S : Finset ℕ) (w : ℕ → ℝ) {q : ℝ} (hq : 0 < q)
    (h a b : ℝ) (hh : 0 < h) :
    area S w q b h =
      q * (level S w (h/q) (a+b) / (h/q)) - level S w h a / h := by
  have hz : (∑ p ∈ S, w p * cap (q^2) (h^2 / (p:ℝ))) =
      q^2 * (∑ p ∈ S, w p * max 0 ((h/q)^2 / (p:ℝ) - 1)) -
        ∑ p ∈ S, w p * max 0 (h^2 / (p:ℝ) - 1) := by
    rw [mul_sum, ← sum_sub_distrib]
    refine sum_congr rfl fun p _ => ?_
    rw [cap, ← hinge hq, mul_sub, mul_left_comm (w p) (q^2)]
  rw [area, hz]
  unfold level
  field_simp
  ring

theorem stencil_eq (S : Finset ℕ) (w : ℕ → ℝ) {q : ℝ} (hq : 0 < q) (hq1 : q < 1)
    (h a b : ℝ) (hh : 0 < h) :
    reading S w q b h =
      -stencil q (level S w (q*h) (a-b) / (q*h))
        (level S w h a / h) (level S w (h/q) (a+b) / (h/q)) := by
  rw [TurnResolvent.step S w hq hq1 b h hh, increment S w hq h a b hh,
      increment S w hq (q*h) (a-b) b (by positivity),
      mul_div_cancel_left₀ _ hq.ne', sub_add_cancel]
  exact factor _ _ _ _

/-- A narrow reading at the signed shift k, with one reference level per shift. -/
def narrow (q : ℝ) (E : ℤ → ℝ) (k : ℤ) :=
  -stencil q (E (k-1)) (E k) (E (k+1))

theorem width_sum (q : ℝ) (E : ℤ → ℝ) (n : ℕ) :
    (∑ i ∈ range n, ∑ j ∈ range n, q^i*q^j*narrow q E ((i:ℤ)-j)) =
      -stencil (q^n) (E (-(n:ℤ))) (E 0) (E n) := by
  let K : ℕ → ℕ → ℝ := fun i j => E ((i:ℤ)-j)
  have h0 (i j : ℕ) : K (i+1) (j+1) = K i j := by simp [K]
  have hk (i j : ℕ) : narrow q E ((i:ℤ)-j) = -mixed q K i j := by
    rw [stationary q K i j (h0 i j)]
    unfold narrow stencil
    simp only [K, Nat.cast_add, Nat.cast_one]
    rw [show (i:ℤ)+1-j=i-j+1 by omega, show (i:ℤ)-(j+1)=i-j-1 by omega]
    ring
  simp_rw [hk, mul_neg, sum_neg_distrib]
  change -stack q (mixed q K) n = _
  rw [boundary]
  simp only [K, Nat.cast_zero, sub_zero, zero_sub, sub_self]
  unfold stencil
  ring

/-- The output at every translate has the same finite prime set, zero
    weights being harmless. The two ends may be any number n of steps apart
    from the center. -/
theorem translate (S : Finset ℕ) (w : ℕ → ℝ) {q : ℝ} (hq : 0 < q) (hq1 : q < 1)
    (h a b : ℝ) (hh : 0 < h) (n : ℕ) (hn : 0 < n) :
    (∑ i ∈ range n, ∑ j ∈ range n, q^i*q^j *
       reading S w q b (q^((j:ℤ)-i)*h)) =
       reading S w (q^n) (n*b) h := by
  let E : ℤ → ℝ := fun k =>
    level S w (q^(-k)*h) (a+(k:ℝ)*b) / (q^(-k)*h)
  have hw (k : ℤ) : reading S w q b (q^(-k)*h) = narrow q E k := by
    rw [stencil_eq S w hq hq1 _ (a+(k:ℝ)*b) b (by positivity)]
    unfold narrow
    simp only [E, show -(k-1) = 1 + -k by omega, show -(k+1) = -k-1 by omega,
      zpow_add₀ hq.ne', zpow_sub₀ hq.ne', zpow_one, Int.cast_sub,
      Int.cast_add, Int.cast_one]
    rw [mul_assoc, div_mul_eq_mul_div, show a+((k:ℝ)-1)*b=a+k*b-b by ring,
      show a+((k:ℝ)+1)*b=a+k*b+b by ring]
  have hu (i j : ℕ) : reading S w q b (q^((j:ℤ)-i)*h) = narrow q E ((i:ℤ)-j) := by
    simpa only [neg_sub] using hw ((i:ℤ)-j)
  simp_rw [hu]
  rw [width_sum, stencil_eq S w (pow_pos hq n) (pow_lt_one₀ hq.le hq1 hn.ne') h a _ hh]
  simp only [E, zpow_natCast, zpow_neg, zpow_zero, inv_inv, inv_one, one_mul, Int.cast_zero,
    zero_mul, add_zero, Int.cast_neg, Int.cast_natCast, neg_mul, ← sub_eq_add_neg]
  rw [inv_mul_eq_div]

/-- Actual orientation of the project's second quaternion coefficient. -/
theorem full_turn (S : Finset ℕ) (w : ℕ → ℝ) {q : ℝ} (hq : 0 < q) (hq8 : q^2 = 1/8)
    (h a b : ℝ) (hh : 0 < h) (f : ℕ → ℝ)
    (hf1 : f 1 = level S w (q*h) (a-b))
    (hf8 : f 8 = level S w h a)
    (hf64 : f 64 = level S w (h/q) (a+b)) :
    loop (TurnDifference.points f 1) 2 =
      jet 1 0 ⟨energy (TurnDifference.points f 1) 2 / 2,
        56*h*reading S w q b h,0,0⟩ := by
  have hq1 : q < 1 := by nlinarith
  rw [TurnStack.quaternion q h 0 0 f hq8 hh.ne', hf1, hf8, hf64,
      stencil_eq S w hq hq1 h a b hh]
  simp only [mul_zero, zero_div, add_zero, sub_zero]
  rw [show q * level S w (h/q) (a+b) / h = level S w (h/q) (a+b) / (h/q) by
    field_simp]
  rw [show ∀ x : ℝ, -56*(h*x) = 56*h*(-x) from fun x => by ring]

/-- The 21-by-21 grid is supported on the 41 offsets -20,...,20. -/
theorem grid_turn (S : Finset ℕ) (w : ℕ → ℝ) {q : ℝ}
    (hq : 0 < q) (hq14 : q^14 = 1/2)
    (h a b : ℝ) (hh : 0 < h) (f : ℕ → ℝ)
    (hf1 : f 1 = level S w (q^21*h) (a-21*b))
    (hf8 : f 8 = level S w h a)
    (hf64 : f 64 = level S w (h/q^21) (a+21*b)) :
    loop (TurnDifference.points f 1) 2 =
      jet 1 0 ⟨energy (TurnDifference.points f 1) 2 / 2,
        56*h*(∑ i ∈ range 21, ∑ j ∈ range 21, q^i*q^j *
          reading S w q b (q^((j:ℤ)-i)*h)),0,0⟩ := by
  have hq1 : q < 1 := by
    by_contra! hn
    linarith [one_le_pow₀ hn (n := 14)]
  have hq8 : (q^21)^2 = 1/8 := by
    rw [show (q^21)^2 = (q^14)^3 by ring, hq14]
    norm_num
  rw [translate S w hq hq1 h a b hh 21 (by decide)]
  -- Reduce the natural-number cast in the centering.
  simp only [Nat.cast_ofNat]
  exact full_turn S w (pow_pos hq _) hq8 h a _ hh f hf1 hf8 hf64

/-- The strict arithmetic margins after an external bound on the zero mass.
    The bound on that mass and the explicit formula are separate inputs. -/
theorem margins (S4 S8 q : ℝ) (h4 : S4 ≤ 167/100) (h8 : S8 ≤ 148/100)
    (hq : q^2 = 1/8) :
    (S4-8*(1-1/2)^2)/6 < -1/20 ∧ (S8-8*(1-q)^2)/6 < -3/10 := by
  have hq' : q < 354/1000 := by nlinarith
  constructor <;> nlinarith

#print axioms hinge
#print axioms increment
#print axioms stencil_eq
#print axioms width_sum
#print axioms translate
#print axioms full_turn
#print axioms grid_turn
#print axioms margins
end FieldTarget.CylinderThesis.TurnWidth
