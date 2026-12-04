import SexticThetaRoot

namespace SuperZetaResearch.LiuComparison

/-- T_n is the nth power sum of the roots of T³-3T²-23. -/
def thetaTraceState : ℕ → ℕ × ℕ × ℕ
  | 0 => (3, 3, 9)
  | n+1 => let s := thetaTraceState n
           (s.2.1, s.2.2, 3*s.2.2 + 23*s.1)

def thetaTrace (n : ℕ) : ℕ := (thetaTraceState n).1

theorem thetaTrace_recurrence (n : ℕ) :
    thetaTrace (n+3) = 3*thetaTrace (n+2) + 23*thetaTrace n := rfl

section Pairings

variable {K : Type*} [Field K]

private theorem code_power_step {x : K} (hx : x^3-3*x^2-23=0) (n : ℕ) :
    x^(n+3) = 3*x^(n+2)+23*x^n := by
  simp only [pow_add]
  linear_combination x^n * hx

def CubicCode (x : K) : Prop := x^3-3*x^2-23=0

theorem thetaTrace_as_power_sum (a b c : K)
    (hs : a+b+c=3) (hp : a*b+b*c+c*a=0)
    (ha : CubicCode a) (hb : CubicCode b) (hc : CubicCode c) (n : ℕ) :
    (thetaTrace n : K) = a^n+b^n+c^n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    match n with
    | 0 => norm_num [thetaTrace, thetaTraceState]
    | 1 => simpa [thetaTrace, thetaTraceState] using hs.symm
    | 2 =>
      change (9 : K) = _
      linear_combination -(a+b+c+3)*hs + 2*hp
    | k+3 =>
      rw [thetaTrace_recurrence, Nat.cast_add, Nat.cast_mul, Nat.cast_mul,
        ih (k+2) (by omega), ih k (by omega),
        code_power_step ha, code_power_step hb, code_power_step hc]
      push_cast
      ring

/-- When Frobenius fixes a and exchanges b,c, the trace is a third residue.
The integer exceptions come from g(0),g(2),g(3),g(-1). -/
theorem transposition_trace (a b c : K) (hs : a+b+c=3) (hp : a*b+b*c+c*a=0)
    (ha : CubicCode a) (h3 : (3:K)≠0) (h23 : (23:K)≠0) :
    a^2+2*b*c=3*a*(a-2) ∧ 3*a*(a-2)≠0 ∧ 3*a*(a-2)≠9 := by
  unfold CubicCode at ha
  constructor
  · linear_combination 2*hp - 2*a*hs
  constructor
  · intro h
    rcases mul_eq_zero.mp h with h | h
    · rcases mul_eq_zero.mp h with h | h
      · exact h3 h
      · rw [h] at ha
        apply h23
        linear_combination -ha
    · rw [sub_eq_zero.mp h] at ha
      apply pow_ne_zero 3 h3
      linear_combination -ha
  · intro h
    have hz : (3:K)*(a-3)*(a+1)=0 := by linear_combination h
    rcases mul_eq_zero.mp hz with h | h
    · rcases mul_eq_zero.mp h with h | h
      · exact h3 h
      · rw [sub_eq_zero.mp h] at ha
        apply h23
        linear_combination -ha
    · have he : a=(-1:K) := by linear_combination h
      rw [he] at ha
      apply pow_ne_zero 3 h3
      linear_combination -ha

end Pairings

#print axioms thetaTrace_recurrence
#print axioms thetaTrace_as_power_sum
#print axioms transposition_trace

end SuperZetaResearch.LiuComparison
