import TertiaryCounts

/-! Finite sampling certificate. A single class which is large everywhere
remains large after any probability average. The same prime band is used
in each dilation. The sum exchange retains its exact coverage. -/
namespace FieldTarget.PrimePairs.CommonBand
open Finset
noncomputable section

variable {ι α : Type} (S : Finset ι) (a : ι → ℝ)

def avg (x : ι → ℝ) := ∑ i ∈ S, a i * x i

theorem coverage (P : Finset α) (w : α → ℝ) (hit : ι → α → ℝ) :
    avg S a (fun i => ∑ p ∈ P, hit i p * w p) =
      ∑ p ∈ P, avg S a (fun i => hit i p) * w p := by
  simp only [avg, mul_sum,sum_mul,mul_assoc]
  rw [sum_comm]

theorem persistent {x : ι → ℝ} {t : ℝ} (ha : ∀ i ∈ S, 0 ≤ a i)
    (hn : ∑ i ∈ S, a i = 1) (hx : ∀ i ∈ S, t ≤ x i) : t ≤ avg S a x := by
  calc
    t = (∑ i ∈ S, a i) * t := by rw [hn, one_mul]
    _ ≤ avg S a x := by
      rw [sum_mul]
      exact sum_le_sum fun i hi => mul_le_mul_of_nonneg_left (hx i hi) (ha i hi)

theorem class_energy (x d c : ℝ) :
    ((x+d-2*c)/6)^2 + 3*((x-d)/6)^2 + 2*((x+d+c)/6)^2 =
      (x^2+d^2+c^2)/6 := by ring

/-- x is total minus the target log width divided by 4, d is parity,
c is the signed trace reading. Each is averaged before taking its square.
The three constants use the unweighted Euclidean norm. -/
theorem thresholds {x d c g : ℝ} (hg : 0 ≤ g) :
    (g ≤ (x+d-2*c)/6 → 6*g^2 ≤ x^2+d^2+c^2) ∧
    (g ≤ (x-d)/6 → 18*g^2 ≤ x^2+d^2+c^2) ∧
    (g ≤ (x+d+c)/6 → 12*g^2 ≤ x^2+d^2+c^2) := by
  refine ⟨?_,?_,?_⟩
  · intro h
    nlinarith only [pow_le_pow_left₀ hg h 2,sq_nonneg (x-d),sq_nonneg (2*x+c),sq_nonneg (2*d+c)]
  · intro h
    nlinarith only [pow_le_pow_left₀ hg h 2,sq_nonneg (x+d),sq_nonneg c]
  · intro h
    nlinarith only [pow_le_pow_left₀ hg h 2,sq_nonneg (x-d),sq_nonneg (x-c),sq_nonneg (d-c)]

/-- Works for every finite family of normalized class readings, in any
degree. A single positive weighted average below the threshold for the
selected class contradicts persistent excess for that class. -/
theorem escape {γ : Type} (f : γ → ι → ℝ) (ha : ∀ i ∈ S, 0 ≤ a i)
    (hn : ∑ i ∈ S, a i = 1) {t : ℝ} (h : ∀ k, avg S a (f k) < t) :
    ∀ k, ∃ i ∈ S, f k i < t := by
  intro k
  by_contra! hh
  exact (h k).not_ge (persistent S a ha hn hh)

/-- Conclude for the three class readings at one residue. Inputs are the
centered channels of the averaged sample, not pointwise suprema. -/
theorem three_escapes (i s t : ι → ℝ) (ha : ∀ k ∈ S, 0 ≤ a k)
    (hn : ∑ k ∈ S, a k = 1) {x d c g u : ℝ} (hg : 0 ≤ g)
    (hi : avg S a i = u + (x+d-2*c)/6)
    (hs : avg S a s = u + (x-d)/6)
    (ht : avg S a t = u + (x+d+c)/6)
    (h : x^2+d^2+c^2 < 6*g^2) :
    (∃ k ∈ S, i k < u+g) ∧ (∃ k ∈ S, s k < u+g) ∧ (∃ k ∈ S, t k < u+g) := by
  obtain ⟨h₁,h₂,h₃⟩ := thresholds (x:=x) (d:=d) (c:=c) hg
  refine ⟨?_,?_,?_⟩
  · by_contra! hf
    exact h.not_ge (h₁ (by linarith only [hi,persistent S a ha hn hf]))
  · by_contra! hf
    have hh := h₂ (by linarith only [hs,persistent S a ha hn hf])
    nlinarith only [h,hh,sq_nonneg g]
  · by_contra! hf
    have hh := h₃ (by linarith only [ht,persistent S a ha hn hf])
    nlinarith only [h,hh,sq_nonneg g]

/-- Opposite sign control in a commutator fiber by total and identity.
W is mass per group element, u a common baseline, e the identity.
The identity's excess is subtracted, so we need a lower bound there. -/
theorem relative_cap {G : Type} (D : Finset G) (e : G) (W : G → ℝ)
    {b u v : ℝ} (hb : 0 ≤ b)
    (ht : ∑ g ∈ D, W g ≤ D.card * (u+v)) (he : u-v ≤ W e) :
    b * (∑ g ∈ D, W g) - b * D.card * W e ≤ 2*b*D.card*v := by
  have h := mul_le_mul_of_nonneg_left he (show 0 ≤ b * D.card by positivity)
  linarith only [h,mul_le_mul_of_nonneg_left ht hb]

end
end FieldTarget.PrimePairs.CommonBand

#print axioms FieldTarget.PrimePairs.CommonBand.coverage
#print axioms FieldTarget.PrimePairs.CommonBand.persistent
#print axioms FieldTarget.PrimePairs.CommonBand.class_energy
#print axioms FieldTarget.PrimePairs.CommonBand.thresholds
#print axioms FieldTarget.PrimePairs.CommonBand.escape
#print axioms FieldTarget.PrimePairs.CommonBand.three_escapes
#print axioms FieldTarget.PrimePairs.CommonBand.relative_cap
