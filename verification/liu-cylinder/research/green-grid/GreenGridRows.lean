import GreenGridApart
import OrbitZero
import OrbitFits

/-! Arbitrary choices of partners for each prime, with no column bound. -/
noncomputable section
namespace GreenGrid.Direct
open Real Filter NumberField Finset FieldTarget FieldTarget.PrimePairs AxisSparse
open OAI.NumberTheory.ExtendedRiemannHypothesis.Primes
open scoped Classical
variable {K : Type} [Field K] [NumberField K] {q : ℕ} {P : ScaleParams}

open FieldTarget.OrbitZero
open private prime_sum from OrbitZero
variable {s : Scale q P} {t : ℝ} (g : Gal(K/ℚ))

def limitLog (s : Scale q P) := (2*(P.J:ℝ)+102)*log s.b

theorem log_upper (s : Scale q P) :
    log ((s.m:ℝ)^2 * (s.b:ℝ)^102) = limitLog s := by
  have hb : 0 < (s.b:ℝ) := by exact_mod_cast s.b_pos
  have hm : 0 < (s.m:ℝ) := by exact_mod_cast s.m_pos
  rw [log_mul (by positivity) (by positivity),log_pow, log_pow,
    s.m_eq,Nat.cast_pow,log_pow,limitLog]
  push_cast
  ring

theorem sum_bound (ht : t ∈ s.H.carrier) :
    (∑ p ∈ active s t, primeWeight g p) ≤ limitLog s * (1 + limitLog s) := by
  have hu : (1:ℝ) ≤ (s.m:ℝ)^2 * (s.b:ℝ)^102 :=
    one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by exact_mod_cast s.m_pos))
      (one_le_pow₀ (by exact_mod_cast s.b_pos))
  rw [← log_upper]
  exact (sum_le_sum fun p _ => primeWeight_le g p).trans
    (prime_sum hu _ (fun p hp => by exact_mod_cast CylinderDet.core_upper s ht hp))

theorem row (ht : t ∈ s.H.carrier) {A : Finset Nat.Primes} (ha : A ⊆ active s t)
    (hd : A.card ≤ 3*s.b^99) :
    (∑ p ∈ A, primeWeight g p) ≤ 3*s.b*limitLog s / (s.m:ℝ)^2 := by
  have hb : 0 < (s.b:ℝ) := by exact_mod_cast s.b_pos
  have hm : 0 < (s.m:ℝ) := by exact_mod_cast s.m_pos
  have hl : 0 ≤ limitLog s :=
    mul_nonneg (by positivity) (log_nonneg (by exact_mod_cast s.b_pos))
  have hc : (A.card:ℝ) ≤ 3*(s.b:ℝ)^99 := by exact_mod_cast hd
  have he (p) (hp : p ∈ A) :
      primeWeight g p ≤ limitLog s / ((s.m:ℝ)^2*(s.b:ℝ)^98) := by
    have hp0 : 0 < (p.val:ℝ) := by exact_mod_cast p.property.pos
    have hlo : (s.m:ℝ)^2*(s.b:ℝ)^98 ≤ (p.val:ℝ) := by
      exact_mod_cast TurnReading.core_lower s ht (ha hp)
    have hhi : (p.val:ℝ) ≤ (s.m:ℝ)^2*(s.b:ℝ)^102 := by
      exact_mod_cast CylinderDet.core_upper s ht (ha hp)
    refine (primeWeight_le g p).trans (div_le_div₀ hl ?_ (by positivity) hlo)
    exact (log_le_log hp0 hhi).trans_eq (log_upper s)
  apply (sum_le_sum he).trans
  rw [sum_const,nsmul_eq_mul]
  exact (mul_le_mul_of_nonneg_right hc (show 0 ≤ limitLog s / ((s.m:ℝ)^2*(s.b:ℝ)^98)
    by positivity)).trans_eq (by field_simp)

def selected (A : Finset Nat.Primes) (rows : Nat.Primes → Finset Nat.Primes) (w : Nat.Primes → ℝ) :=
  ∑ p ∈ A, w p * ∑ r ∈ rows p, w r

def sparse (s : Scale q P) (t : ℝ) (rows : Nat.Primes → Finset Nat.Primes) :=
  ∀ p ∈ active s t, rows p ⊆ active s t ∧ (rows p).card ≤ 3*s.b^99

theorem charge (ht : t ∈ s.H.carrier) {rows : Nat.Primes → Finset Nat.Primes}
    (h : sparse s t rows) :
    selected (active s t) rows (primeWeight g) ≤
      (3 * (limitLog s)^2 * (1+limitLog s) / s.b) * (edge s)^2 := by
  have hb : 0 < (s.b:ℝ) := by exact_mod_cast s.b_pos
  have hm : 0 < (s.m:ℝ) := by exact_mod_cast s.m_pos
  have hl : 0 ≤ limitLog s :=
    mul_nonneg (by positivity) (log_nonneg (by exact_mod_cast s.b_pos))
  unfold selected
  refine (sum_le_sum (fun p hp => mul_le_mul_of_nonneg_left
    (row g ht (h p hp).1 (h p hp).2) (primeWeight_nonneg g p))).trans ?_
  rw [← sum_mul]
  refine (mul_le_mul_of_nonneg_right (sum_bound g ht) (by positivity :
    0 ≤ 3*s.b*limitLog s / (s.m:ℝ)^2)).trans_eq ?_
  unfold edge
  field_simp

theorem negligible (hq : 1 < q) (P : ScaleParams) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ k : ℕ in atTop, ∀ s : Scale q P, s.b = q^k →
      3*(limitLog s)^2*(1+limitLog s) / s.b ≤ ε := by
  let C := 2*(P.J:ℝ)+102
  have ht : Tendsto (fun k : ℕ => ((q^k:ℕ):ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp (tendsto_pow_atTop_atTop_of_one_lt hq)
  filter_upwards [ht.eventually (OrbitFits.polylog (3*C^2) 2 (half_pos he)),
    ht.eventually (OrbitFits.polylog (3*C^3) 3 (half_pos he))] with k h₂ h₃ s hb
  have hpos : 0 < (s.b:ℝ) := by exact_mod_cast s.b_pos
  apply (div_le_iff₀ hpos).mpr
  change 3*(C*log s.b)^2*(1+C*log s.b) ≤ _
  rw [hb]
  linarith only [h₂,h₃]

#print axioms log_upper
#print axioms sum_bound
#print axioms row
#print axioms charge
#print axioms negligible
end GreenGrid.Direct
