import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace OrbExits30
open Complex Real
open scoped ComplexConjugate

noncomputable def cyl (W : ℂ) := Complex.exp (-2 * Real.pi * I * W)

theorem ratio (A B : ℂ) : cyl B / cyl A = cyl (B-A) := by
  unfold cyl
  rw [mul_sub, Complex.exp_sub]

theorem translate (W : ℂ) (k : ℤ) : cyl (W+k) = cyl W := by
  unfold cyl
  rw [show -2 * (Real.pi : ℂ) * I * (W + k) =
    -2 * (Real.pi : ℂ) * I * W + ((-k : ℤ) : ℂ) * (2 * Real.pi * I) by
      push_cast; ring, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

theorem intrinsic (A B c : ℂ) (k m : ℤ) :
    cyl (B+c+k) / cyl (A+c+m) = cyl (B-A) := by
  rw [translate, translate, ratio, show B+c-(A+c)=B-A by ring]

theorem deck (A B c : ℂ) (k : ℤ)
    (sq : ∀ z : ℂ, conj (conj z + c) + c = z + 1)
    (lift : B = conj A + c + k) (orient : (B-A).im < 0) :
    let h := -(B-A).im
    0 < h ∧ (B-A).re = 1/2+(k:ℝ) ∧
    B-A = 1/2 - (h:ℂ)*I + k ∧
    cyl B / cyl A = -(Real.exp (-2*Real.pi*h) : ℂ) := by
  have hc := congrArg Complex.re (sq 0)
  simp at hc
  have hr : (B-A).re = 1/2+(k:ℝ) := by rw [lift]; simp; linarith
  let h := -(B-A).im
  have rep : B-A = 1/2 - (h:ℂ)*I + k := by
    apply Complex.ext
    · simpa using hr
    · simp [h]
  refine ⟨neg_pos.mpr orient, hr, rep, ?_⟩
  change cyl B / cyl A = -(Real.exp (-2*Real.pi*h) : ℂ)
  rw [ratio, rep, translate, cyl, Complex.ofReal_exp]
  push_cast
  rw [show -2 * (Real.pi : ℂ) * I * (1/2 - (h:ℂ)*I) =
    -2 * (Real.pi : ℂ) * h - Real.pi * I by
      linear_combination 2*(Real.pi:ℂ)*h * Complex.I_sq, Complex.exp_sub_pi_mul_I]

theorem halfLoop (D P : ℂ) (b θ h : ℝ) (k n : ℤ)
    (hd : D.re = 1/2+(n:ℝ)) (hi : D.im = -h)
    (hp : P.re = (2*(k:ℝ)+1-θ)/2) (hb : P.im = Real.pi*b) :
    cyl (D+P) = cyl D * cyl P ∧ (D+P).im = -h+Real.pi*b ∧
    (D+P).re = -θ/2 + ((n+k+1:ℤ):ℝ) := by
  simp only [cyl, mul_add, Complex.exp_add, add_im, add_re, hi, hb, hd, hp]
  push_cast
  exact ⟨trivial, trivial, by ring⟩

theorem complement (D P : ℂ) (m n : ℤ) :
    (P+D-m)+(P-D-n) = 2*P-((m+n:ℤ):ℂ) := by push_cast; ring

def Pair (L U V : ℂ) := L * Complex.exp V = U ∧ -L * Complex.exp U = V

theorem forward {L U V : ℂ} (hl : L ≠ 0) (pair : Pair L U V) :
    let x := U * Complex.exp U
    x ≠ 0 ∧ V * Complex.exp V = -x ∧ L = -(U*V)/x := by
  have hu : U ≠ 0 := pair.1 ▸ mul_ne_zero hl (Complex.exp_ne_zero V)
  have hx := mul_ne_zero hu (Complex.exp_ne_zero U)
  refine ⟨hx, ?_, (eq_div_iff hx).mpr ?_⟩
  · linear_combination -Complex.exp U * pair.1 + -Complex.exp V * pair.2
  · linear_combination -U * pair.2

theorem backward {x U V : ℂ} (hx : x ≠ 0) (u : U * Complex.exp U = x)
    (v : V * Complex.exp V = -x) : Pair (-(U*V)/x) U V := by
  constructor
  · rw [div_mul_eq_mul_div, div_eq_iff hx]
    linear_combination -U * v
  · rw [← neg_div, div_mul_eq_mul_div, div_eq_iff hx]
    linear_combination V * u

theorem locus {μ L U V : ℂ} (hm : μ ≠ 0) (hl : L ≠ 0)
    (u : U * Complex.exp U = -μ/L) (v : V * Complex.exp V = μ/L) :
    Pair L U V ∧ -(L^2)*Complex.exp U*Complex.exp V = μ ↔ U*V = μ := by
  have fact : Pair L U V → -(L^2)*Complex.exp U*Complex.exp V = U*V := by
    intro p
    linear_combination (-L*Complex.exp U)*p.1 + U*p.2
  constructor
  · rintro ⟨p,h⟩
    exact (fact p).symm.trans h
  · intro prod
    have p := backward (div_ne_zero (neg_ne_zero.mpr hm) hl) u (by rw [v, neg_div, neg_neg] : V * Complex.exp V = -(-μ/L))
    rw [prod, show -μ/(-μ/L)=L by field_simp] at p
    exact ⟨p, (fact p).trans prod⟩

theorem complete (A B : ℂ) : cyl B = cyl A ↔ ∃ k : ℤ, B = A+k := by
  constructor
  · intro h
    obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.mp h
    refine ⟨-n, ?_⟩
    push_cast
    have hnz : (-2 : ℂ) * Real.pi * I ≠ 0 := by
      exact mul_ne_zero (mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)) I_ne_zero
    apply mul_left_cancel₀ hnz
    linear_combination hn
  · rintro ⟨k,rfl⟩
    exact translate _ _

theorem periods (a b c r : ℂ) (sum : a+b=c) (diff : a-b= -I*r) :
    2*Real.pi*I*a = Real.pi*r + I*Real.pi*c ∧
    2*Real.pi*I*b = -Real.pi*r + I*Real.pi*c := by
  constructor
  · linear_combination (Real.pi : ℂ)*I*(sum + diff) - (Real.pi : ℂ)*r*Complex.I_sq
  · linear_combination (Real.pi : ℂ)*I*(sum - diff) + (Real.pi : ℂ)*r*Complex.I_sq

#print axioms complete
#print axioms periods
#print axioms ratio
#print axioms translate
#print axioms intrinsic
#print axioms deck
#print axioms halfLoop
#print axioms complement
#print axioms forward
#print axioms backward
#print axioms locus
end OrbExits30


