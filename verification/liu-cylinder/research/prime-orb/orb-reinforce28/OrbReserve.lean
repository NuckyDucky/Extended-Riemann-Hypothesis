module
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-! ## A telescoping precision bound independent of the channel library -/
@[expose] public section
noncomputable section
namespace PrimeOrb.Reserve

/-- Cap the low debit at the midpoint. The second summand covers the
high debit by successive differences. Both parts are increasing. -/
def account (A N j : ℝ) := min (2/(N-j+1)) (4/N) + (N-j+A)⁻¹

theorem nonneg {A N j : ℝ} (ha : 1 ≤ A) (hj : j ≤ N) (hn : 0 < N) :
    0 ≤ account A N j := by
  have hg : 0 ≤ N-j := sub_nonneg.mpr hj
  have hp : 0 < A := by linarith
  unfold account
  exact add_nonneg (le_min (by positivity) (by positivity)) (by positivity)

theorem final (A N : ℝ) : account A N N ≤ 4/N + A⁻¹ := by
  unfold account
  simp only [sub_self,zero_add]
  exact add_le_add (min_le_right _ _) le_rfl

theorem reciprocal {x : ℝ} (hx : 1 < x) :
    x⁻¹ + (x^2)⁻¹ ≤ (x-1)⁻¹ := by
  have hy : 0 < x-1 := sub_pos.mpr hx
  have hp : 0 < x := by linarith
  field_simp
  nlinarith

theorem advance {A N j τ : ℝ} (ha : 1 ≤ A) (hj : j+1 ≤ N) (hn : 0 < N)
    (low : 2/(N-j+1) + τ ≤ 2/(N-(j+1)+1))
    (high : ¬ 2*j < N → τ ≤ ((N-j+A)^2)⁻¹) :
    account A N j + τ ≤ account A N (j+1) := by
  have hp : 0 < N-j := by linarith
  have hz : N-(j+1)+1 = N-j := by ring
  have hy : N-(j+1)+A = N-j+A-1 := by ring
  have hx : 1 < N-j+A := by linarith
  unfold account
  rw [hy,hz]
  by_cases hl : 2*j < N
  · rw [add_right_comm]
    have cap : 2/(N-j) ≤ 4/N := (div_le_div_iff₀ hp hn).mpr (by linarith)
    rw [min_eq_left cap]
    rw [hz] at low
    exact add_le_add ((add_le_add (min_le_left _ _) le_rfl).trans low)
      (inv_anti₀ (by linarith) (by linarith))
  · rw [add_assoc]
    have hmono : 2/(N-j+1) ≤ 2/(N-j) :=
      div_le_div_of_nonneg_left (by norm_num) hp (by linarith)
    exact add_le_add (min_le_min hmono le_rfl)
      ((add_le_add le_rfl (high hl)).trans (reciprocal hx))

def offset (q : ℕ) : ℝ := 1000 * (q:ℝ)^2

theorem offset_one {q : ℕ} (hq : 1 < q) : 1 ≤ offset q := by
  have h : 1 ≤ (q:ℝ) := by exact_mod_cast hq.le
  unfold offset
  nlinarith

#print axioms nonneg
#print axioms final
#print axioms advance
#print axioms offset_one
end PrimeOrb.Reserve
