import SexticFrobeniusGram

/-! The difference of two ordered theta readings retains the direction of a
Frobenius three-cycle after fixing the sign of the discriminant root. -/

namespace SuperZetaResearch.LiuComparison

section
variable {K : Type*} [Field K]

theorem sextic_derivative_vandermonde (a b c : K)
    (hs : a + b + c = 0) (hprod : a * b * c = 1) :
    (sexticRootCode a - sexticRootCode b) *
      (sexticRootCode b - sexticRootCode c) *
      (sexticRootCode c - sexticRootCode a) =
      -27 * ((a - b) * (b - c) * (c - a)) := by
  have hab : sexticRootCode a - sexticRootCode b = -3 * c * (a - b) := by
    unfold sexticRootCode
    linear_combination 3 * (a - b) * hs
  have hbc : sexticRootCode b - sexticRootCode c = -3 * a * (b - c) := by
    unfold sexticRootCode
    linear_combination 3 * (b - c) * hs
  have hca : sexticRootCode c - sexticRootCode a = -3 * b * (c - a) := by
    unfold sexticRootCode
    linear_combination 3 * (c - a) * hs
  rw [hab, hbc, hca]
  calc
    _ = -27 * (a * b * c) * ((a - b) * (b - c) * (c - a)) := by ring
    _ = _ := by rw [hprod, mul_one]

private theorem skew_trace_as_pairings (a b c : K) (q : ℕ)
    (hs : a + b + c = 3) (hp : a*b + b*c + c*a = 0)
    (ha : CubicCode a) (hb : CubicCode b) (hc : CubicCode c) :
    (thetaTrace (q+2) : K) - (thetaTrace (2*q+1) : K) =
    (a^q * a^2 + b^q * b^2 + c^q * c^2) -
      ((a^q)^2*a + (b^q)^2*b + (c^q)^2*c) := by
  rw [thetaTrace_as_power_sum a b c hs hp ha hb hc,
    thetaTrace_as_power_sum a b c hs hp ha hb hc, Nat.mul_comm 2 q]
  simp only [pow_add, pow_mul, pow_one]

theorem sextic_skew_trace_cycle (a b c : K) (q : ℕ)
    (hs : a + b + c = 3) (hp : a*b + b*c + c*a = 0)
    (ha : CubicCode a) (hb : CubicCode b) (hc : CubicCode c) :
    ((a^q = b ∧ b^q = c ∧ c^q = a) →
      (thetaTrace (q+2) : K) - (thetaTrace (2*q+1) : K) =
        -((a-b)*(b-c)*(c-a))) ∧
    ((a^q = c ∧ b^q = a ∧ c^q = b) →
      (thetaTrace (q+2) : K) - (thetaTrace (2*q+1) : K) =
        (a-b)*(b-c)*(c-a)) := by
  rw [skew_trace_as_pairings a b c q hs hp ha hb hc]
  constructor <;> rintro ⟨hA,hB,hC⟩ <;> rw [hA,hB,hC] <;> ring

/-- If the power map sends the ordered roots around the cycle one way or
the other, the same trace difference reads opposite signed discriminants. -/
theorem sextic_skew_trace_original_cycles (a b c : K) (q : ℕ) (φ : K →+* K)
    (hφ : ∀ x, φ x = x^q)
    (ha : a^3-a-1=0) (hb : b^3-b-1=0) (hc : c^3-c-1=0)
    (hs : a+b+c=0) (hp : a*b+b*c+c*a = -1) (hprod : a*b*c=1) :
    ((φ a=b ∧ φ b=c ∧ φ c=a) →
      (thetaTrace (q+2) : K) - thetaTrace (2*q+1) = 27*((a-b)*(b-c)*(c-a))) ∧
    ((φ a=c ∧ φ b=a ∧ φ c=b) →
      (thetaTrace (q+2) : K) - thetaTrace (2*q+1) = -27*((a-b)*(b-c)*(c-a))) := by
  have hSq : a^2+b^2+c^2=2 := by
    linear_combination (a+b+c)*hs-2*hp
  have hSqPair : (a*b)^2+(b*c)^2+(c*a)^2=1 := by
    linear_combination (a*b+b*c+c*a-1)*hp-2*(a*b*c)*hs
  have hCodeSum : sexticRootCode a+sexticRootCode b+sexticRootCode c=3 := by
    unfold sexticRootCode
    linear_combination 3*hSq
  have hCodePair : sexticRootCode a*sexticRootCode b+sexticRootCode b*sexticRootCode c+
      sexticRootCode c*sexticRootCode a=0 := by
    unfold sexticRootCode
    linear_combination 9*hSqPair-6*hSq
  have hCodePower {x y : K} (h : φ x = y) : sexticRootCode x ^ q = sexticRootCode y := by
    rw [← hφ (sexticRootCode x), sexticRootCode_map φ x, h]
  have h := sextic_skew_trace_cycle _ _ _ q hCodeSum hCodePair
    (sexticRootCode_polynomial ha) (sexticRootCode_polynomial hb) (sexticRootCode_polynomial hc)
  have hΔ := sextic_derivative_vandermonde a b c hs hprod
  constructor
  · rintro ⟨hA,hB,hC⟩
    rw [h.1 ⟨hCodePower hA,hCodePower hB,hCodePower hC⟩, hΔ]
    ring
  · rintro ⟨hA,hB,hC⟩
    rw [h.2 ⟨hCodePower hA,hCodePower hB,hCodePower hC⟩, hΔ]

end

private def thetaTraceModState (p : ℕ) : ℕ → ℕ × ℕ × ℕ
  | 0 => (3 % p, 3 % p, 9 % p)
  | n+1 =>
    let s := thetaTraceModState p n
    (s.2.1, s.2.2, (3*s.2.2+23*s.1) % p)

private theorem thetaTraceModState_eq (p n : ℕ) :
    thetaTraceModState p n =
      ((thetaTraceState n).1 % p, (thetaTraceState n).2.1 % p, (thetaTraceState n).2.2 % p) := by
  have step (a c : ℕ) : (3*(c % p)+23*(a % p)) % p = (3*c+23*a) % p := by
    calc
      _ = ((3*(c % p)) % p+(23*(a % p)) % p) % p := Nat.add_mod _ _ _
      _ = _ := by rw [Nat.mul_mod_mod, Nat.mul_mod_mod, ← Nat.add_mod]
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [thetaTraceModState, thetaTraceState, ih, step]

private theorem thetaTraceMod_eq (p n : ℕ) :
    (thetaTraceModState p n).1 = thetaTrace n % p :=
  congrArg Prod.fst (thetaTraceModState_eq p n)

theorem sextic_opposite_trace_residues :
    thetaTrace 48 % 47 = 0 ∧ thetaTrace 49 % 47 = 24 ∧ thetaTrace 95 % 47 = 1 ∧
      thetaTrace 72 % 71 = 0 ∧ thetaTrace 73 % 71 = 22 ∧ thetaTrace 143 % 71 = 51 ∧
      (20^2 + 23 : ℕ) % 47 = 0 ∧ (30^2 + 23 : ℕ) % 71 = 0 ∧
      (47 + thetaTrace 49 % 47 - thetaTrace 95 % 47) % 47 = 27*20 % 47 ∧
      (71 + thetaTrace 73 % 71 - thetaTrace 143 % 71) % 71 = 71 - 27*30 % 71 := by
  simp only [← thetaTraceMod_eq]
  decide +kernel

private noncomputable def sexticRotor : Quaternion ℝ := ⟨1/2, Real.sqrt 3/2, 0, 0⟩
private def swapAxis : Quaternion ℝ := ⟨0, 0, 1, 0⟩

theorem sextic_quaternion_order_axes :
    sexticRotor*swapAxis = ⟨0, 0, 1/2, Real.sqrt 3/2⟩ ∧
    swapAxis*sexticRotor = ⟨0, 0, 1/2, -(Real.sqrt 3/2)⟩ ∧
    sexticRotor*swapAxis ≠ swapAxis*sexticRotor := by
  have h₁ : sexticRotor*swapAxis = ⟨0, 0, 1/2, Real.sqrt 3/2⟩ := by
    apply Quaternion.ext <;> simp [sexticRotor, swapAxis]
  have h₂ : swapAxis*sexticRotor = ⟨0, 0, 1/2, -(Real.sqrt 3/2)⟩ := by
    apply Quaternion.ext <;> simp [sexticRotor, swapAxis]
  refine ⟨h₁,h₂,?_⟩
  intro heq
  rw [h₁,h₂] at heq
  have hk := congrArg (fun z : Quaternion ℝ => z.imK) heq
  change Real.sqrt 3/2 = -(Real.sqrt 3/2) at hk
  have hr : (0:ℝ)<Real.sqrt 3 := Real.sqrt_pos.2 (by norm_num)
  linarith

#print axioms sextic_derivative_vandermonde
#print axioms sextic_skew_trace_cycle
#print axioms sextic_skew_trace_original_cycles
#print axioms sextic_opposite_trace_residues
#print axioms sextic_quaternion_order_axes

end SuperZetaResearch.LiuComparison
