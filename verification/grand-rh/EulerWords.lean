import PrimeSupport

/-! A reversible coordinate change. The output lives only at prime powers.
No nonvanishing, real sign, Satake parameter, or convergence assumption. -/
noncomputable section
namespace GrandRH.PrimeSupport
open Finset ArithmeticFunction

def decodeAt (c : AF) (n : ℕ) : ℂ :=
  if n = 0 then 0
  else if n = 1 then 1
  else (∑ d : n.properDivisors,
    have : d.val < n := (Nat.mem_properDivisors.mp d.property).2
    decodeAt c d.val * c (n/d.val)) / Complex.log n

def decode (c : AF) : AF := ⟨decodeAt c, by rw [decodeAt,ite_eq_left rfl]⟩

@[simp] theorem initial (c : AF) : decode c 1 = 1 := by
  change decodeAt c 1 = _
  rw [decodeAt]
  simp

theorem formula (c : AF) {n : ℕ} (h : 1 < n) :
    decode c n =
       (∑ i ∈ n.properDivisors, decode c i * c (n/i)) / Complex.log n := by
  change decodeAt c n = _
  rw [decodeAt, ite_eq_right (by omega : n ≠ 0), ite_eq_right h.ne']
  conv_rhs => rw [← Finset.sum_attach, Finset.attach_eq_univ]
  rfl

theorem log_ne {n : ℕ} (h : 1 < n) : Complex.log n ≠ 0 := by
  rw [← Complex.ofReal_natCast, ← Complex.ofReal_log (by positivity)]
  exact Complex.ofReal_ne_zero.mpr (Real.log_pos (by exact_mod_cast h)).ne'

theorem proper (a c : AF) (hc : c 1 = 0) {n : ℕ} (hn : n ≠ 0) :
    (a*c) n = ∑ i ∈ n.properDivisors, a i * c (n/i) := by
  rw [ArithmeticFunction.mul_apply, Nat.sum_divisorsAntidiagonal (fun i j => a i * c j),
    ← Nat.cons_self_properDivisors hn, Finset.sum_cons, Nat.div_self (by omega : 0 < n)]
  simp [hc]

theorem decode_eq {a : AF} (ha : a 1 = 1) : decode (channel a) = a := by
  ext n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rcases n.eq_zero_or_pos with h|h
    · simp [h]
    rcases eq_or_ne n 1 with h₁|h₁
    · simp [h₁,ha]
    have hn : 1 < n := by omega
    rw [formula _ hn]
    have he : (∑ i ∈ n.properDivisors, decode (channel a) i * channel a (n/i)) =
        (a * channel a) n := by
      rw [proper _ _ (at_one ha) h.ne']
      exact sum_congr rfl fun i hi => by rw [ih i (Nat.mem_properDivisors.mp hi).2]
    rw [he, equation ha, div_eq_iff (log_ne hn)]
    exact mul_comm _ _

theorem channel_eq {c : AF} (hc : c 1 = 0) : channel (decode c) = c := by
  symm
  refine unique (initial c) ?_
  ext n
  rcases n.eq_zero_or_pos with h|h
  · simp [h]
  rcases eq_or_ne n 1 with h₁|h₁
  · simp [h₁, hc, logSeq,LSeries.logMul]
  have hn : 1 < n := by omega
  rw [proper _ _ hc h.ne']
  change _ = Complex.log n * decode c n
  exact ((div_eq_iff (log_ne hn)).mp (formula c hn).symm).trans (mul_comm _ _)

/-- To reconstruct a finite prefix it suffices to see that prefix of input. -/
theorem no_lookahead {c d : AF} (n : ℕ) (h : ∀ i ≤ n, c i = d i) :
    decode c n = decode d n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases hn : 1 < n
    · rw [formula _ hn, formula d hn]
      congr 1
      apply sum_congr rfl
      intro i hi
      have hi' := (Nat.mem_properDivisors.mp hi).2
      rw [ih i hi' (fun j hj => h j (by omega)),h _ (Nat.div_le_self n i)]
    · interval_cases n <;> simp

def Supported (c : AF) := ∀ n, c n ≠ 0 → IsPrimePow n

theorem Supported.one {c : AF} (h : Supported c) : c 1 = 0 := by
  by_contra he
  exact not_isPrimePow_one (h 1 he)

/-- All normalized multiplicative sequences correspond exactly to assignments
of complex numbers to the prime powers. This is not an automorphy assertion. -/
def equivalence : {a : AF // a.IsMultiplicative} ≃ {c : AF // Supported c} where
  toFun a := ⟨channel a.val,support a.property⟩
  invFun c := ⟨decode c.val, multiplicative (initial c.val) (by
    rw [channel_eq c.property.one]
    exact c.property)⟩
  left_inv a := Subtype.ext (decode_eq a.property.1)
  right_inv c := Subtype.ext (channel_eq c.property.one)

theorem bothways (a : {a : AF // a.IsMultiplicative}) (c : {c : AF // Supported c}) :
    equivalence.symm (equivalence a) = a ∧ equivalence (equivalence.symm c) = c :=
  ⟨equivalence.symm_apply_apply _,equivalence.apply_symm_apply _⟩

#print axioms initial
#print axioms formula
#print axioms log_ne
#print axioms proper
#print axioms decode_eq
#print axioms channel_eq
#print axioms no_lookahead
#print axioms Supported.one
#print axioms bothways
end GrandRH.PrimeSupport
