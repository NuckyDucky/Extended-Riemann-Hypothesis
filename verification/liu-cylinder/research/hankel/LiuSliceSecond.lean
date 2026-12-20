import LiuSliceBudget

/-!
An additional difference on the seven strips.  Its two zero moments
permit a moving logarithmic center in the divisor sum.  On positive
scales the same budget suffices in both directions.
-/
noncomputable section
namespace Scott.Endpoint.Slice

def secondWindow (q x : ℝ) := signed q (q*x) - signed q x

theorem second_eq (q x : ℝ) :
    secondWindow q x = window q (q^2*x) - 2 * window q (q*x) + window q x := by
  unfold secondWindow signed
  rw [← mul_assoc,← sq]
  ring

theorem second_support {q X p : ℝ} (hq : 1 ≤ q) (hX : 0 < X) (hp : 0 < p)
    (h : secondWindow q (X/p) ≠ 0) : X < p ∧ p < q^8 * X := by
  have hqX := le_mul_of_one_le_left hX.le hq
  by_cases ha : signed q (X/p) = 0
  · unfold secondWindow at h
    rw [ha,sub_zero,← mul_div_assoc] at h
    have hb := prime_support hq (hX.trans_le hqX) hp h
    exact ⟨hqX.trans_lt hb.1,by rw [show q^8 * X = q^7 * (q*X) by ring]; exact hb.2⟩
  · have hb := prime_support hq hX hp ha
    refine ⟨hb.1,hb.2.trans_le ?_⟩
    rw [show q^8 * X = q^7 * (q*X) by ring]
    exact mul_le_mul_of_nonneg_left hqX (pow_nonneg (zero_le_one.trans hq) _)

theorem ramp_cancel (a b x h : ℝ) :
    (a+b*(x+2*h)) - 2*(a+b*(x+h)) + (a+b*x) = 0 := by ring

theorem local_tails {w : ℕ → ℝ} {q c : ℝ} {Z : ℝ → ℝ}
    (h : Series w F Z) (hw : w 0 = 0) (hq : 1 < q) (ht : Tails (inc Z c q)) :
    Tails (Local q w) := by
  have hp := zero_lt_one.trans hq
  have ht' : Tails (op q (inc Z c q)) :=
    (((((ht.diff hp _).diff hp _).diff hp _).diff hp _).diff hp _).diff hp _
  have he (y : ℝ) (hy : 0 < y) : Local q w y = -op q (inc Z c q) y := by
    rw [local_eq h hw hq.le hy,compact_eq q (c * Real.log q)]
    rfl
  obtain ⟨C,hC⟩ := ht'.bounded
  constructor
  · refine ⟨C,fun y hy => ?_⟩
    rw [he y hy,abs_neg]
    exact hC y hy
  · have hn := ht'.limit.neg
    rw [neg_zero] at hn
    apply hn.congr'
    exact (Filter.eventually_gt_atTop (0:ℝ)).mono fun y hy => (he y hy).symm

theorem second_polylog {w : ℕ → ℝ} {q c : ℝ} {Z : ℝ → ℝ} (N : ℕ)
    (h : Series w F Z) (hw : w 0 = 0) (hq : 1 < q)
    (ht : ∀ d, 1 ≤ d → Tails (inc Z c d)) :
    Bound (budget N) (step q 1 (Local q w)) ↔ Uniform (budget N) Z c := by
  rw [cancel (budget_envelope N hq) (local_tails h hw hq (ht _ hq.le)) (Or.inr le_rfl)]
  exact polylog N h hw hq ht

#print axioms second_eq
#print axioms second_support
#print axioms ramp_cancel
#print axioms local_tails
#print axioms second_polylog
end Scott.Endpoint.Slice
