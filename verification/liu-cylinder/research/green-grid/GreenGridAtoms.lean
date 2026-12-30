import GreenGridScale

/-! Direct estimates on every admissible prime set, for both tests. -/
noncomputable section
namespace GreenGrid.Direct
open Real Filter NumberField Finset FieldTarget FieldTarget.PrimePairs AxisSparse
open OAI.NumberTheory.ExtendedRiemannHypothesis.Primes
open scoped Classical
variable {K : Type} [Field K] [NumberField K] {q : ℕ} {P : ScaleParams}

def active (s : Scale q P) (t : ℝ) := s.core.primes (t / s.X)
def late (s : Scale q P) : Prop := 12 * (2*P.J+102) ≤ s.b

variable {s : Scale q P} {t : ℝ}

theorem log_cap (hs : late s) (ht : t ∈ s.H.carrier) {p : Nat.Primes} (hp : p ∈ active s t) :
    12 * log p.val ≤ (s.b:ℝ)^2 := by
  have hb : 0 < (s.b:ℝ) := by exact_mod_cast s.b_pos
  have hm : 0 < (s.m:ℝ) := by exact_mod_cast s.m_pos
  have hl : (p.val:ℝ) ≤ (s.m:ℝ)^2*(s.b:ℝ)^102 := by
    exact_mod_cast CylinderDet.core_upper s ht hp
  have h := log_le_log (show 0 < (p.val:ℝ) by exact_mod_cast p.property.pos) hl
  rw [log_mul (by positivity) (by positivity),log_pow,log_pow,s.m_eq,Nat.cast_pow,log_pow] at h
  push_cast at h
  have hJ : 12 * (2*(P.J:ℝ)+102) ≤ (s.b:ℝ) := by exact_mod_cast hs
  linarith only [h,mul_le_mul_of_nonneg_right hJ hb.le,
    mul_le_mul_of_nonneg_left (log_le_self hb.le) (show 0 ≤ 12*(2*(P.J:ℝ)+102) by positivity)]

theorem atom (g : Gal(K/ℚ)) (hs : late s) (ht : t ∈ s.H.carrier)
    {p : Nat.Primes} (hp : p ∈ active s t) :
    primeWeight g p * (12*(s.m:ℝ)^2*(s.b:ℝ)^96) ≤ 1 := by
  have hb : 0 < (s.b:ℝ) := by exact_mod_cast s.b_pos
  have hm : 0 < (s.m:ℝ) := by exact_mod_cast s.m_pos
  have h' : (s.m:ℝ)^2*(s.b:ℝ)^98 ≤ (p.val:ℝ) := by
    exact_mod_cast TurnReading.core_lower s ht hp
  have hw := primeWeight_le g p
  refine (mul_le_mul_of_nonneg_right hw (by positivity : 0 ≤ 12*(s.m:ℝ)^2*(s.b:ℝ)^96)).trans ?_
  have hp0 : 0 < (p.val:ℝ) := by exact_mod_cast p.property.pos
  rw [div_mul_eq_mul_div,div_le_iff₀ hp0,one_mul]
  apply le_trans _ h'
  convert mul_le_mul_of_nonneg_right (log_cap hs ht hp)
    (show 0 ≤ (s.m:ℝ)^2*(s.b:ℝ)^96 by positivity) using 1 <;> ring

theorem mass (g : Gal(K/ℚ)) (hs : late s) (ht : t ∈ s.H.carrier)
    {A : Finset Nat.Primes} (ha : A ⊆ active s t) :
    (∑ p ∈ A, primeWeight g p) * (12*(s.m:ℝ)^2*(s.b:ℝ)^96) ≤ (A.card:ℝ) := by
  rw [sum_mul]
  simpa using sum_le_sum (s := A) (fun p hp => atom g hs ht (ha hp))

theorem cofinal (hq : 1 < q) (P : ScaleParams) :
    ∀ᶠ k : ℕ in atTop, ∀ s : Scale q P, s.b = q^k → late s := by
  filter_upwards [(tendsto_pow_atTop_atTop_of_one_lt hq).eventually
    (eventually_ge_atTop (12 * (2*P.J+102)))] with k hk s he
  rwa [late, he]

#print axioms log_cap
#print axioms atom
#print axioms mass
#print axioms cofinal
end GreenGrid.Direct
