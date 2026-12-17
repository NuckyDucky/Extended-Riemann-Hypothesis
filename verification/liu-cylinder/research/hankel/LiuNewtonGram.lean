import LiuNewtonFinite
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic

/-! The finite test as diagonal entries of two Gram matrices.
The normalization uses the original three quaternion marks. -/
noncomputable section
namespace FieldTarget.Newton
open PaintBlock Real MeasureTheory Filter NumberField
open scoped Classical ComplexConjugate

def monomial (j : ℕ) (x : ℝ) := x^j / (j.factorial:ℝ)
def normalizer (j : ℕ) : ℝ := (j.factorial:ℝ)^2 / ((2*j+1).factorial:ℝ)

theorem normalizer_pos (j : ℕ) : 0 < normalizer j := by
  have h : 0 < (j.factorial:ℝ) := by exact_mod_cast Nat.factorial_pos j
  have h' : 0 < ((2*j+1).factorial:ℝ) := by exact_mod_cast Nat.factorial_pos _
  unfold normalizer
  positivity

def continuousGram (r : ℝ) (j : ℕ) : ℝ :=
  ∫ x : ℝ in Set.Ioi 0, x * (monomial j x)^2 * exp (-(r*x))

theorem exact_integral {r : ℝ} (hr : 0 < r) (j : ℕ) :
    normalizer j * continuousGram r j = 1/r^(2*j+2) := by
  have h := Real.integral_rpow_mul_exp_neg_mul_Ioi
    (a:=((2*j+1:ℕ):ℝ)+1) (by positivity) hr
  rw [add_sub_cancel_right,Real.Gamma_nat_eq_factorial,
    show ((2*j+1:ℕ):ℝ)+1 = ((2*j+2:ℕ):ℝ) by push_cast; ring, Real.rpow_natCast] at h
  simp only [Real.rpow_natCast] at h
  have he (x : ℝ) : x * (monomial j x)^2 * exp (-(r*x)) =
      x^(2*j+1) * exp (-(r*x)) / (j.factorial:ℝ)^2 := by
    rw [monomial,pow_succ x (2*j),mul_comm 2 j,pow_mul]
    ring
  unfold continuousGram normalizer
  simp_rw [he]
  rw [integral_div,h,div_pow,one_pow]
  have hf : (j.factorial:ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero _
  have hg : ((2*j+1).factorial:ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero _
  field_simp

/-- D gives the three cyclic differences. Their squared norm is the
quadratic form for the negative of the original block T. -/
def energy (x : ℝ) : ℝ :=
  (∑ i, (act D (positive (x:ℂ)) i)^2) / 18

theorem energy_pair (x : ℝ) :
    energy x = -pair T (positive (x:ℂ)) (positive (x:ℂ)) / 18 := by
  simp only [energy,pow_two,PaintBlock.cross]

theorem energy_eq (x : ℝ) : energy x = x^2 := by
  rw [energy_pair,positive,PaintBlock.radial]
  simp only [Complex.conj_ofReal,← Complex.ofReal_mul,Complex.ofReal_re]
  ring

theorem energy_gap (x : ℝ) :
    let X := positive (x:ℂ)
    energy x = (matched X X - independent X X)/2 := by
  dsimp only
  rw [energy_pair,← difference]
  ring

def reading (a : ℝ) (j : ℕ) (p : Nat.Primes) :=
  logp p * monomial j (logp p) * exp ((-a * logp p)/2)

theorem atom_square (a : ℝ) (j : ℕ) (p : Nat.Primes) :
    atom a (2*j+1) p = normalizer j * energy (reading a j p) := by
  have hf : (j.factorial:ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero _
  simp only [energy_eq,reading,atom,normalizer,monomial,mul_pow]
  rw [show exp (-a * logp p/2)^2 = exp (-a * logp p) by
    rw [pow_two,← exp_add]; congr 1; ring,
    pow_succ,mul_comm 2 j,pow_mul]
  field_simp

variable (K : Type) [Field K] [NumberField K]

def discreteGram (B U : ℕ) (a : ℝ) (j : ℕ) :=
  ∑ p ∈ through U, if B < p.val then (singles K p:ℝ) * energy (reading a j p) else 0

theorem exact_sum (B U : ℕ) (a : ℝ) (j : ℕ) :
    cutoffSum K B U a (2*j+1) = normalizer j * discreteGram K B U a j := by
  rw [cutoffSum,discreteGram,Finset.mul_sum]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [primeEntry,atom_square]
  split <;> ring

theorem pass_iff_gram {a R : ℝ} (ha : 1 < a) (hR : 0 < R) (B U j : ℕ) :
    Pass K B U a R (2*j+2) ↔
      continuousGram (a-1) j - continuousGram R j < discreteGram K B U a j := by
  rw [Pass,show 2*j+2-1 = 2*j+1 by omega,exact_sum,← exact_integral (sub_pos.mpr ha),
    ← exact_integral hR,← mul_sub,mul_lt_mul_iff_of_pos_left (normalizer_pos _)]

def GramLists (B : ℕ → ℕ) (a R : ℝ) : Prop :=
  ∀ N : ℕ, ∃ t : ℕ, N < t ∧ ∃ U : ℕ, B N < U ∧
    ∀ k : ℕ, 1 ≤ k → k ≤ N →
      let j := 3*k*t-1
      continuousGram (a-1) j - continuousGram R j < discreteGram K (B N) U a j

theorem lists_iff_gram (B : ℕ → ℕ) {a R : ℝ} (ha : 1 < a) (hR : 0 < R) :
    Lists K B a R ↔ GramLists K B a R := by
  have he (k t : ℕ) (hk : 1 ≤ k) (ht : 0 < t) : k*(6*t) = 2*(3*k*t-1)+2 := by
    have h : 0 < 3*k*t := by positivity
    rw [show k*(6*t) = 2*(3*k*t) by ring]
    omega
  constructor
  · intro h N
    obtain ⟨t,ht,U,hU,hk⟩ := h N
    refine ⟨t,ht,U,hU,fun k h₁ h₂ => ?_⟩
    apply (pass_iff_gram K ha hR _ _ _).mp
    rw [← he k t h₁ (by omega)]
    exact hk k h₁ h₂
  · intro h N
    obtain ⟨t,ht,U,hU,hk⟩ := h N
    refine ⟨t,ht,U,hU,fun k h₁ h₂ => ?_⟩
    rw [he k t h₁ (by omega)]
    exact (pass_iff_gram K ha hR _ _ _).mpr (hk k h₁ h₂)

theorem statement_iff_gram (B : ℕ → ℕ) : _root_.ExtendedRiemannHypothesis.Statement ↔
    ∀ (K : Type) [Field K] [NumberField K], ∃ᶠ j : ℕ in atTop,
      GramLists K B (center j) (radius j) := by
  rw [statement_iff_finite B]
  exact ⟨fun h K _ _ => (h K).mono fun j =>
    (lists_iff_gram K B (geometry j).1 (geometry j).2.1).mp,
    fun h K _ _ => (h K).mono fun j =>
    (lists_iff_gram K B (geometry j).1 (geometry j).2.1).mpr⟩

end FieldTarget.Newton
end
#print axioms FieldTarget.Newton.statement_iff_gram
#print axioms FieldTarget.Newton.energy_gap
