import Family
/- Nick's ordered word experiment. Use the original reversible slots and simultaneous
   R,C of Family.lean. No assumption of a common Frobenius basis across primes. -/
noncomputable section
open scoped Quaternion ComplexConjugate
open MovingFamily
namespace DeltaWords

/-- The coordinate convention from FieldTarget.packPaint in Discriminant23PaintedFrobenius.
    The ordered word identities only require this four-coordinate definition. -/
def packPaint (a b : ℂ) : Quaternion ℝ := ⟨a.re, a.im, b.re, b.im⟩

local notation "Q" => ℍ[ℝ]
set_option maxHeartbeats 3800000

def skew (a b c : Q) := (a*b*c).re - (c*b*a).re

theorem family (a b c : Q) :
    skew (R a) (R b) (R c) = skew a b c ∧
    skew (C a) (C b) (C c) = skew a b c := by
  simp only [skew,(ordered_invariant a b c).1,(ordered_invariant a b c).2,
    (ordered_invariant c b a).1,(ordered_invariant c b a).2,and_self]

def pair (z : ℂ) := packPaint z (conj z)
def lhs (c z : ℂ) (m : ℕ) := packPaint ((c*z)^m) ((c*conj z)^m)

theorem left (c z : ℂ) (m : ℕ) :
    packPaint (c^m) 0 * pair (z^m) = lhs c z m := by
  rw [lhs, mul_pow,mul_pow]
  apply Quaternion.ext <;> simp [pair,packPaint] <;> ring

theorem right (c z : ℂ) (m : ℕ) :
    pair (z^m) * packPaint (c^m) 0 = pair ((c*z)^m) := by
  rw [mul_pow]
  generalize c^m = r
  generalize z^m = s
  apply Quaternion.ext <;> simp [pair,packPaint] <;> ring

theorem flat (a b c : ℂ) : skew (pair a) (pair b) (pair c) = 0 := by
  simp [pair,packPaint,skew]; ring

def signal (c z : ℂ) (m : ℕ) := skew (lhs c z 1) (lhs c z 2) (lhs c z m)
def both (c z : ℂ) (m : ℕ) := signal c z m + signal c (conj z) m
def tr (z : ℂ) := 2*z.re
def det (z : ℂ) := z.re^2 + z.im^2

theorem swap (c z : ℂ) (m : ℕ) : both c (conj z) m = both c z m := by
  simp [both,add_comm]

theorem fourth (z : ℂ) :
    signal (-Complex.I) z 3 = det z * tr z ^ 2 * (tr z ^ 2 - 4*det z) := by
  simp [signal,lhs,skew,packPaint,tr,det,pow_succ]; ring

theorem first (a : ℝ) (z : ℂ) :
    both (a-Complex.I) z 3 =
      2*(a^2+1)*det z*(tr z^2-4*det z)*((a^2+1)*tr z^2-4*a^2*det z) := by
  simp [both,signal,lhs,skew,packPaint,tr,det,pow_succ]; ring

theorem nextWord (a : ℝ) (z : ℂ) :
    both (a-Complex.I) z 4 = 2*a*tr z * both (a-Complex.I) z 3 := by
  rw [first]
  simp [both,signal,lhs,skew,packPaint,tr,det,pow_succ]; ring

theorem alternatives (z : ℂ) (hd : 0 < det z) (h : tr z^2 < 4*det z) :
    both (1-Complex.I) z 3 ≠ 0 ∨ both (2-Complex.I) z 3 ≠ 0 := by
  have e1 := first 1 z
  have e2 := first 2 z
  norm_num only [Complex.ofReal_one,Complex.ofReal_ofNat] at e1 e2
  rw [e1,e2]
  by_cases t : 2*tr z^2-4*det z = 0
  · right
    exact mul_ne_zero (mul_ne_zero (by positivity) (sub_ne_zero.mpr h.ne))
      (by linarith)
  · left
    exact mul_ne_zero (mul_ne_zero (by positivity) (sub_ne_zero.mpr h.ne)) t

theorem recover (a : ℝ) (z : ℂ) (ha : a ≠ 0) (hw : both (a-Complex.I) z 3 ≠ 0) :
    both (a-Complex.I) z 4 / (2*a*both (a-Complex.I) z 3) = tr z := by
  rw [nextWord]
  field_simp

theorem intSignal (z : ℂ) :
    both (1-Complex.I) z 3 = 8*det z*(tr z^2-2*det z)*(tr z^2-4*det z) := by
  have e := first 1 z
  rw [Complex.ofReal_one] at e
  rw [e]; ring

theorem oldClass (t d : ZMod 23)
    (h : (t = 2 ∧ d = 1) ∨ (t = 0 ∧ d = -1) ∨ (t = -1 ∧ d = 1)) :
    8*d*(t^2-2*d)*(t^2-4*d) = if t = -1 then 1 else if t = 2 then 0 else 5 := by
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> decide

#print axioms family
#print axioms left
#print axioms right
#print axioms flat
#print axioms swap
#print axioms fourth
#print axioms first
#print axioms nextWord
#print axioms alternatives
#print axioms recover
#print axioms intSignal
#print axioms oldClass
/- Phase c=exp(-iπ/3), so c²-c+1=0. Use the sum over the two orders of
   the eigenvalue labels. The weight is on the LEFT in each channel. -/
def phase : ℂ := (1 - (Real.sqrt 3 : ℂ)*Complex.I)/2

theorem start (z : ℂ) : both phase z 3 =
    3/2*det z*(tr z^2-4*det z)*(tr z^2-det z) := by
  have aux (a b : ℝ) :
      both (a-b*Complex.I) z 3 =
      2*(a^2+b^2)*det z*b^2*(tr z^2-4*det z)*((a^2+b^2)*tr z^2-4*a^2*det z) := by
    simp [both,signal,lhs,skew,packPaint,tr,det,pow_succ]; ring
  have e := aux (1/2) (Real.sqrt 3/2)
  push_cast at e
  rw [phase,show (1 - (Real.sqrt 3:ℂ)*Complex.I)/2=1/2-(Real.sqrt 3:ℂ)/2*Complex.I by ring,
    e,div_pow (Real.sqrt 3),Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)]
  ring

theorem firstZeros (z : ℂ) :
    both phase z 0 = 0 ∧ both phase z 1 = 0 ∧ both phase z 2 = 0 := by
  refine ⟨?_,?_,?_⟩ <;> simp [both,signal,lhs,skew,packPaint,phase,pow_succ] <;> ring

theorem root (z : ℂ) :
    let w := phase*z
    w^4 - (tr z:ℂ)*w^3 + ((tr z:ℂ)^2-det z)*w^2 -
      (tr z:ℂ)*det z*w + (det z:ℂ)^2 = 0 := by
  have c : phase^2 = phase-1 := by
    have sq : (Real.sqrt 3:ℂ)^2=3 := by exact_mod_cast Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)
    unfold phase
    rw [div_pow,sub_sq,mul_pow,sq,Complex.I_sq]; ring
  have e : z^2 - (tr z:ℂ)*z + det z = 0 := by
    apply Complex.ext <;> simp [tr,det,pow_two] <;> ring
  dsimp only
  have hh : (phase*z)^2 - phase*(tr z:ℂ)*(phase*z) + phase^2*det z = 0 := by
    linear_combination phase^2 * e
  calc
    _ = ((phase*z)^2 - phase*(tr z:ℂ)*(phase*z) + phase^2*det z) *
        ((phase*z)^2 - (1-phase)*(tr z:ℂ)*(phase*z) + (1-phase)^2*det z) := by
          generalize phase*z = w
          linear_combination (-(det z:ℂ)^2 * (phase^2-phase-1) +
            ((tr z:ℂ)^2-2*det z)*w^2 - (tr z:ℂ)*det z*w) * c
    _ = 0 := by rw [hh,zero_mul]

theorem sequence (z : ℂ) (m : ℕ) :
    (phase*z)^(m+4) - (tr z:ℂ)*(phase*z)^(m+3) +
    ((tr z:ℂ)^2-det z)*(phase*z)^(m+2) -
    (tr z:ℂ)*det z*(phase*z)^(m+1) + (det z:ℂ)^2*(phase*z)^m = 0 := by
  simp only [pow_add]
  linear_combination (phase*z)^m * root z

theorem recurrence (z : ℂ) (m : ℕ) :
    both phase z (m+4) - tr z * both phase z (m+3) +
      (tr z^2-det z) * both phase z (m+2) - tr z*det z * both phase z (m+1) +
      det z^2 * both phase z m = 0 := by
  have skewlin (a b : Q) (x : ℂ) :
      skew a b (lhs phase x (m+4)) - tr x * skew a b (lhs phase x (m+3)) +
      (tr x^2-det x) * skew a b (lhs phase x (m+2)) -
      tr x*det x * skew a b (lhs phase x (m+1)) +
      det x^2 * skew a b (lhs phase x m) = 0 := by
    have eq := sequence x m
    have ec := sequence (conj x) m
    have T : tr (conj x) = tr x := by simp [tr]
    have D : det (conj x) = det x := by simp [det]
    rw [T,D] at ec
    unfold skew lhs packPaint
    rw [show (phase*x)^(m+4) = (tr x:ℂ)*(phase*x)^(m+3) -
         ((tr x:ℂ)^2-det x)*(phase*x)^(m+2) +
         (tr x:ℂ)*det x*(phase*x)^(m+1) - (det x:ℂ)^2*(phase*x)^m by linear_combination eq]
    rw [show (phase*conj x)^(m+4) = (tr x:ℂ)*(phase*conj x)^(m+3) -
         ((tr x:ℂ)^2-det x)*(phase*conj x)^(m+2) +
         (tr x:ℂ)*det x*(phase*conj x)^(m+1) - (det x:ℂ)^2*(phase*conj x)^m by linear_combination ec]
    simp only [Quaternion.re_mul,Quaternion.imI_mul,Quaternion.imJ_mul,Quaternion.imK_mul,
      Complex.mul_re,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,Complex.sub_re,Complex.sub_im,
      Complex.add_re,Complex.add_im,pow_two]; ring
  have u := skewlin (lhs phase z 1) (lhs phase z 2) z
  have v := skewlin (lhs phase (conj z) 1) (lhs phase (conj z) 2) (conj z)
  rw [show tr (conj z) = tr z by simp [tr], show det (conj z)=det z by simp [det]] at v
  unfold both signal
  linear_combination u + v

theorem ratio (z : ℂ) (hn : both phase z 3 ≠ 0) :
    both phase z 4 / both phase z 3 = tr z := by
  obtain ⟨e0,e1,e2⟩ := firstZeros z
  have e := recurrence z 0
  norm_num [e0,e1,e2] at e
  exact (div_eq_iff hn).mpr (by linear_combination e)

theorem unsquared (p : ℕ) (hp : p.Prime) (t k : ℤ) (hk : k ≠ 0) :
    (t:ℝ)^2 ≠ (k:ℝ)^2 * (p:ℝ)^11 := by
  intro e
  have ne : (p:ℝ) ≠ 0 := by exact_mod_cast hp.ne_zero
  have h : ((t:ℝ)/((k:ℝ)*p^5))^2 = p := by
    have h' : (k:ℝ) ≠ 0 := by exact_mod_cast hk
    field_simp
    linear_combination e
  apply hp.irrational_sqrt
  refine ⟨|(t:ℚ)/((k:ℚ)*p^5)|,?_⟩
  push_cast
  rw [← Real.sqrt_sq_eq_abs,h]

theorem deltaRecover {p : ℕ} (hp : p.Prime) (t : ℤ) (z : ℂ)
    (ht : tr z = t) (hd : det z = (p:ℝ)^11) :
    both phase z 3 ≠ 0 ∧ both phase z 4 / both phase z 3 = t := by
  have e1 := unsquared p hp t 1 (by decide)
  have e2 := unsquared p hp t 2 (by decide)
  norm_num at e1 e2
  have pos : 0 < (p:ℝ) := by exact_mod_cast hp.pos
  have hn : both phase z 3 ≠ 0 := by
    rw [start,ht,hd]
    exact mul_ne_zero (mul_ne_zero (by positivity) (sub_ne_zero.mpr e2)) (sub_ne_zero.mpr e1)
  exact ⟨hn,(ratio z hn).trans ht⟩

theorem corrected (a d X : ℂ) :
    (1-a*X+d*X^2) * (1+a*X+(a^2-d)*X^2+a*d*X^3+d^2*X^4) =
      1-(a^3-3*d*a)*X^3+d^3*X^6 := by ring

#print axioms start
#print axioms firstZeros
#print axioms recurrence
#print axioms deltaRecover
#print axioms corrected
/- Coefficient-level bridge all the way to the corrected Euler factor. -/
namespace Series
open PowerSeries
local notation "K" => (PowerSeries.C (R := ℝ))
def S (z : ℂ) (k : ℕ) : PowerSeries ℝ :=
  PowerSeries.mk (fun n => (-1:ℝ)^n * both phase z (k+n))

lemma step (z : ℂ) (k : ℕ) :
    S z k = K (both phase z k) - X * S z (k+1) := by
  ext n
  cases n with
  | zero => simp [S]
  | succ n =>
    simp only [S,coeff_mk,map_sub,coeff_succ_X_mul,coeff_C,Nat.succ_ne_zero,
      ite_false,pow_succ]
    rw [show k+n.succ=k+1+n by omega]
    ring

lemma recSeries (z : ℂ) :
    S z 4 - K (tr z)*S z 3 + K (tr z^2-det z)*S z 2 -
      K (tr z*det z)*S z 1 + K (det z^2)*S z 0 = 0 := by
  ext n
  simp only [map_add,map_sub,map_zero,coeff_C_mul,S,coeff_mk]
  rw [← map_sub,coeff_C_mul,coeff_mk]
  rw [Nat.add_comm 4 n,Nat.add_comm 3 n,Nat.add_comm 2 n,Nat.add_comm 1 n,Nat.zero_add]
  linear_combination (-1:ℝ)^n * recurrence z n

theorem allOrders (z : ℂ) :
    (1 + K (tr z)*X + (K (tr z)^2-K (det z))*X^2 +
      K (tr z)*K (det z)*X^3 + K (det z)^2*X^4) * S z 3 =
      K (both phase z 3) := by
  have a := recSeries z
  obtain ⟨h0,h1,h2⟩ := firstZeros z
  rw [step z 0,step z 1,step z 2,h0,h1,h2] at a
  simp only [map_zero,map_sub,map_pow,map_mul] at a
  have b := step z 3
  linear_combination b - X * a

#print axioms allOrders
end Series
end DeltaWords
