import SexticThetaRoot

/-! Frobenius pairings of the three integral derivative labels for X³-X-1. -/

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

/-- Rows are the three labeled coordinates, columns are the three directions. -/
def codeFrame (v : Fin 3 → K) (i j : Fin 3) : K := v (i+j)

def codePairing (v : Fin 3 → K) (q : ℕ) (a b : Fin 3) : K :=
  ∑ i, (codeFrame v i a)^q * codeFrame v i b

omit [Field K] in
theorem codeFrame_eq_positiveFrame (v : Fin 3 → K) (i j : Fin 3) :
    codeFrame v i j = positiveFrameMatrix v i j := by
  fin_cases i <;> fin_cases j <;> rfl

private theorem code_gram (v : Fin 3 → K)
    (hs : v 0+v 1+v 2=3) (hp : v 0*v 1+v 1*v 2+v 2*v 0=0) (a b : Fin 3) :
    (∑ i : Fin 3, codeFrame v i a * codeFrame v i b) = if a=b then 9 else 0 := by
  have hd : v 0^2+v 1^2+v 2^2=9 := by
    linear_combination (v 0+v 1+v 2+3)*hs-2*hp
  fin_cases a <;> fin_cases b <;>
    norm_num [codeFrame_eq_positiveFrame, positiveFrameMatrix, Fin.sum_univ_three] <;>
    first | linear_combination hd | linear_combination hp

/-- t describes the labeled shift induced by the qth power, including q=p^e. -/
theorem codePairing_of_shift (v : Fin 3 → K) (q : ℕ) (t : Fin 3)
    (hf : ∀ i, (v i)^q=v (i+t))
    (hs : v 0+v 1+v 2=3) (hp : v 0*v 1+v 1*v 2+v 2*v 0=0) (a b : Fin 3) :
    codePairing v q a b = if a+t=b then 9 else 0 := by
  unfold codePairing
  have hr (i : Fin 3) : (codeFrame v i a)^q=codeFrame v i (a+t) := by
    simpa only [codeFrame, add_assoc] using hf (i+a)
  simp_rw [hr]
  exact code_gram v hs hp (a+t) b

private theorem iterated_code_shift (v : Fin 3 → K) (p : ℕ) (t : Fin 3)
    (hf : ∀ i, (v i)^p=v (i+t)) (e : ℕ) (i : Fin 3) :
    (v i)^(p^e)=v (i+e • t) := by
  induction e with
  | zero => simp
  | succ e ih => rw [pow_succ,pow_mul,ih,hf,succ_nsmul,add_assoc]

open private positive_row_symmetric from PrimitiveThetaMinors

/-- Apply the label calculation to the scaled positive theta frame itself. -/
theorem sextic_theta_pairing_at_depth (h3 : (3:K)≠0) {w u v : K}
    (hw : w^2+w+1=0) (huv : 3*(u*v)=1) (p : ℕ) (t : Fin 3)
    (hf : ∀ i, (3*sexticPositiveRow w u v i)^p=3*sexticPositiveRow w u v (i+t))
    (e : ℕ) (a b : Fin 3) :
    codePairing (fun i => 3*sexticPositiveRow w u v i) (p^e) a b =
      if a+e • t=b then 9 else 0 := by
  obtain ⟨hs,hp⟩ := positive_row_symmetric h3 hw huv
  apply codePairing_of_shift _ _ _ (iterated_code_shift _ p t hf e)
  · linear_combination 3*hs
  · linear_combination 9*hp

/-- Each of the three cyclic permutation matrices has determinant +1. -/
theorem codePairing_det_of_shift (v : Fin 3 → K) (q : ℕ) (t : Fin 3)
    (hf : ∀ i, (v i)^q=v (i+t))
    (hs : v 0+v 1+v 2=3) (hp : v 0*v 1+v 1*v 2+v 2*v 0=0) :
    (Matrix.of (codePairing v q)).det=729 := by
  rw [Matrix.det_fin_three]
  simp only [Matrix.of_apply, codePairing_of_shift v q t hf hs hp]
  fin_cases t <;> norm_num [Fin.add_def]

theorem codePairing_diagonal_trace (v : Fin 3 → K) (q : ℕ)
    (hs : v 0+v 1+v 2=3) (hp : v 0*v 1+v 1*v 2+v 2*v 0=0)
    (hv : ∀ i, CubicCode (v i)) :
    codePairing v q 0 0=(thetaTrace (q+1) : K) := by
  rw [thetaTrace_as_power_sum _ _ _ hs hp (hv 0) (hv 1) (hv 2)]
  simp [codePairing, codeFrame, Fin.sum_univ_three, pow_succ]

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

theorem thetaTrace_examples : thetaTrace 102 % 101 = 9 ∧ thetaTrace 194 % 193 = 0 := by
  decide +kernel

#print axioms thetaTrace_recurrence
#print axioms thetaTrace_as_power_sum
#print axioms codeFrame_eq_positiveFrame
#print axioms codePairing_of_shift
#print axioms sextic_theta_pairing_at_depth
#print axioms codePairing_det_of_shift
#print axioms codePairing_diagonal_trace
#print axioms transposition_trace
#print axioms thetaTrace_examples

end SuperZetaResearch.LiuComparison
