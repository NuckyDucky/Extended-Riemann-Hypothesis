import LiuEndpoint

/-!
Finite support of the six differences of Liu's actual smooth weight.
Here q is the scale ratio (at least one). A seventh difference
compares adjacent translates and has no fitted parameter.
-/
noncomputable section
namespace Scott.Endpoint.Slice
open Real

def step (q a : ℝ) (f : ℝ → ℝ) (x : ℝ) := f (q*x) - a * f x
def three (q a b c : ℝ) (f : ℝ → ℝ) := step q a (step q b (step q c f))
def op (q : ℝ) (f : ℝ → ℝ) :=
  three q (q^3) (q^2) q (three q 1 q⁻¹ q⁻¹ f)
def window (q x : ℝ) := -op q F x
def signed (q x : ℝ) := window q (q*x) - window q x

theorem slide (q a b c d : ℝ) (f : ℝ → ℝ) :
    step q d (three q a b c f) = three q a b c (step q d f) := by
  funext x
  unfold three step
  ring

theorem commute (q a b c d e g : ℝ) (f : ℝ → ℝ) :
    three q a b c (three q d e g f) = three q d e g (three q a b c f) := by
  change step q a (step q b (step q c (three q d e g f))) = _
  rw [slide, slide, slide]
  rfl

theorem vanish_low (q x : ℝ) : three q (q^3) (q^2) q low x = 0 := by
  unfold three step low
  ring

theorem high_first {q x : ℝ} (hq : 0 < q) (hx : 0 < x) :
    step q q⁻¹ high x = 4*(1-q⁻¹) - log q/(q*x) := by
  unfold step high
  rw [log_mul hq.ne' hx.ne']
  field_simp
  ring

theorem high_second {q x : ℝ} (hq : 0 < q) (hx : 0 < x) :
    step q q⁻¹ (step q q⁻¹ high) x = 4*(1-q⁻¹)^2 := by
  change step q q⁻¹ high (q*x) - q⁻¹ * step q q⁻¹ high x = _
  rw [high_first hq (mul_pos hq hx), high_first hq hx]
  field_simp
  ring

theorem vanish_high {q x : ℝ} (hq : 0 < q) (hx : 0 < x) :
    three q 1 q⁻¹ q⁻¹ high x = 0 := by
  change step q q⁻¹ (step q q⁻¹ high) (q*x) - 1 * step q q⁻¹ (step q q⁻¹ high) x = 0
  rw [high_second hq (mul_pos hq hx), high_second hq hx]
  ring

theorem three_zero {q x a b c : ℝ} {f : ℝ → ℝ}
    (h : ∀ n : ℕ, n ≤ 3 → f (q^n*x) = 0) :
    three q a b c f x = 0 := by
  have h0 : f x = 0 := by simpa using h 0 (by decide)
  have h1 : f (q*x) = 0 := by simpa using h 1 (by decide)
  have h2 : f (q*(q*x)) = 0 := by rw [show q*(q*x) = q^2*x by ring]; exact h 2 (by decide)
  have h3 : f (q*(q*(q*x))) = 0 := by
    rw [show q*(q*(q*x)) = q^3*x by ring]
    exact h 3 (by decide)
  simp only [three,step,h0,h1,h2,h3,mul_zero,sub_zero]

theorem three_congr {q x a b c : ℝ} {f g : ℝ → ℝ}
    (h : ∀ n : ℕ, n ≤ 3 → f (q^n*x) = g (q^n*x)) :
    three q a b c f x = three q a b c g x := by
  have h0 : f x = g x := by simpa using h 0 (by decide)
  have h1 : f (q*x) = g (q*x) := by simpa using h 1 (by decide)
  have h2 : f (q*(q*x)) = g (q*(q*x)) := by
    rw [show q*(q*x) = q^2*x by ring]; exact h 2 (by decide)
  have h3 : f (q*(q*(q*x))) = g (q*(q*(q*x))) := by
    rw [show q*(q*(q*x)) = q^3*x by ring]
    exact h 3 (by decide)
  simp only [three,step,h0,h1,h2,h3]

theorem left_cut {q x : ℝ} (hq : 1 ≤ q) (hx : 0 < x) (h : q^6*x ≤ 1) :
    window q x = 0 := by
  unfold window op
  rw [commute,neg_eq_zero]
  apply three_zero
  intro n hn
  refine (three_congr (g := low) ?_).trans (vanish_low ..)
  intro m hm
  have hr : q^m*(q^n*x) ≤ 1 := by
    rw [← mul_assoc, ← pow_add]
    exact (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hq (by omega : m+n ≤ 6)) hx.le).trans h
  exact ite_eq_left hr

theorem right_cut {q x : ℝ} (hq : 1 ≤ q) (hx : 1 ≤ x) :
    window q x = 0 := by
  have hq' := zero_lt_one.trans_le hq
  have hx' := zero_lt_one.trans_le hx
  unfold window op
  rw [neg_eq_zero]
  apply three_zero
  intro n _
  refine (three_congr (g := high) ?_).trans (vanish_high hq' (by positivity))
  intro m _
  have hr : 1 ≤ q^m*(q^n*x) :=
    one_le_mul_of_one_le_of_one_le (one_le_pow₀ hq)
      (one_le_mul_of_one_le_of_one_le (one_le_pow₀ hq) hx)
  unfold F
  split
  · rename_i h
    rw [le_antisymm h hr]
    norm_num [low, high]
  · rfl

theorem support {q x : ℝ} (hq : 1 ≤ q) (hx : 0 < x)
    (h : q^7*x ≤ 1 ∨ 1 ≤ x) : signed q x = 0 := by
  unfold signed
  rcases h with h|h
  · have hu : q^6 * x ≤ 1 := by
      exact (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hq (by decide : 6 ≤ (7:ℕ))) hx.le).trans h
    rw [left_cut hq (show 0 < q*x from mul_pos (zero_lt_one.trans_le hq) hx)
      (by rw [show q^6*(q*x) = q^7*x by ring]; exact h), left_cut hq hx hu, sub_zero]
  · rw [right_cut hq (one_le_mul_of_one_le_of_one_le hq h), right_cut hq h, sub_zero]

theorem prime_support {q X p : ℝ} (hq : 1 ≤ q) (hX : 0 < X) (hp : 0 < p)
    (h : signed q (X/p) ≠ 0) : X < p ∧ p < q^7 * X := by
  constructor
  · by_contra! hn
    exact h (support hq (div_pos hX hp) (Or.inr ((one_le_div hp).mpr hn)))
  · by_contra! hn
    exact h (support hq (div_pos hX hp)
      (Or.inl (by rw [← mul_div_assoc, div_le_one hp]; exact hn)))

#print axioms commute
#print axioms vanish_low
#print axioms vanish_high
#print axioms left_cut
#print axioms right_cut
#print axioms support
#print axioms prime_support
end Scott.Endpoint.Slice
