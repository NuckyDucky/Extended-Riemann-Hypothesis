module
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity

/-!
## A logarithm from finite price comparisons

No continuity of the price F is assumed. On a uniform mesh the error
between the left and right endpoint sums telescopes to a single
difference of reciprocals. We can spend any positive error budget.
-/

@[expose] public section
noncomputable section
namespace PrimeOrb.Mesh
open Real
set_option maxHeartbeats 1100000

variable {a b U H P h s : ℝ} {F : ℝ → ℝ}

/-- A strict left cutoff may be pushed to its limiting value. -/
theorem approach {A B L : ℝ} (ha : 0 < a) (hs : 0 < s) (hs' : s < 1)
    (ht : 0 ≤ b) (hl : 0 ≤ L)
    (bound : ∀ D, a ≤ D → s*D < a+b → A ≤ B + L/D) :
    A ≤ B + L*s/(a+b) := by
  by_contra! fail
  have ab : B < A := (le_add_of_nonneg_right (by positivity : 0 ≤ L*s/(a+b))).trans_lt fail
  have pos := sub_pos.mpr ab
  have room : L/(A-B) < (a+b)/s := by
    have p := (div_lt_iff₀ (by positivity : 0 < a+b)).mp
      (show L*s/(a+b) < A-B by linarith only [fail])
    rw [div_lt_div_iff₀ pos hs]
    linarith only [p]
  have start : a < (a+b)/s := by
    rw [lt_div_iff₀ hs]
    exact (mul_lt_of_lt_one_right ha hs').trans_le (le_add_of_nonneg_right ht)
  obtain ⟨D,low,high⟩ := exists_between (max_lt start room)
  have dp := ha.trans (max_lt_iff.mp low).1
  have dp' := (div_lt_iff₀ pos).mp (max_lt_iff.mp low).2
  have small := bound D (max_lt_iff.mp low).1.le ((lt_div_iff₀' hs).mp high)
  have : L/D < A-B := (div_lt_iff₀' dp).mpr dp'
  linarith only [small,this]

theorem logarithm (ha : 0 < a) (hb : a ≤ b) :
    (b-a)/b ≤ log b - log a := by
  have hp := ha.trans_le hb
  rw [← log_div hp.ne' ha.ne']
  refine le_trans ?_ (one_sub_inv_le_log_of_pos (div_pos hp ha))
  rw [inv_div,sub_div,div_self hp.ne']

def Local (F : ℝ → ℝ) (a P U H : ℝ) : Prop :=
  ∀ t v : ℝ, 0 ≤ t → t ≤ v → v ≤ P →
    F t - F v ≤ (v-t)*U + H*((v-t)/(a+t))

theorem finite (ha : 0 < a) (hH : 0 ≤ H) (p : Local F a P U H)
    (hh : 0 ≤ h) (n : ℕ) (top : n*h ≤ P) :
    F 0 - F (n*h) ≤ n*h*U + H*(log (a+n*h) - log a) +
      H*h*(1/a-1/(a+n*h)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    push_cast at top ⊢
    let u := n*h
    let v := (n+1:ℝ)*h
    have eq : v-u = h := by unfold u v; ring
    have hp : 0 ≤ u := by unfold u; positivity
    have le : u ≤ v := sub_nonneg.mp (hh.trans eq.ge)
    have main := p u v hp le top
    have logg := logarithm (by positivity : 0 < a+u) (add_le_add le_rfl le)
    rw [add_sub_add_left_eq_sub] at logg
    have e : (v-u)/(a+u) = (v-u)/(a+v) + h*(1/(a+u)-1/(a+v)) := by
      rw [← eq]
      ring
    rw [e] at main
    specialize ih (le.trans top)
    change F 0 - F u ≤ u*U + H*(log (a+u) - log a) + H*h*(1/a-1/(a+u)) at ih
    change F 0 - F v ≤ v*U + H*(log (a+v) - log a) + H*h*(1/a-1/(a+v))
    linarith only [ih,main,mul_le_mul_of_nonneg_left logg hH]

theorem bound (ha : 0 < a) (hP : 0 ≤ P) (hH : 0 ≤ H) (p : Local F a P U H) :
    F 0 - F P ≤ P*U + H*log ((a+P)/a) := by
  rw [log_div (by positivity) ha.ne']
  by_contra! fail
  let r := F 0 - F P - (P*U + H*(log (a+P)-log a))
  have rp : 0 < r := sub_pos.mpr fail
  obtain ⟨n,hn⟩ := exists_nat_gt (H*P/(a*r))
  have np : 0 < (n:ℝ) := lt_of_le_of_lt (by positivity) hn
  let w := P / n
  have endpt : n*w = P := mul_div_cancel₀ _ np.ne'
  have wp : 0 ≤ w := div_nonneg hP np.le
  have e := finite ha hH p wp n endpt.le
  rw [endpt] at e
  have small : H*w*(1/a) < r := by
    unfold w
    rw [div_lt_iff₀ (by positivity : 0 < a*r)] at hn
    field_simp
    linarith only [hn]
  have err := mul_le_mul_of_nonneg_left
    (sub_le_self (1/a) (by positivity : 0 ≤ 1/(a+P))) (mul_nonneg hH wp)
  unfold r at small
  linarith only [e,err,small]

#print axioms approach
#print axioms finite
#print axioms bound
end PrimeOrb.Mesh
