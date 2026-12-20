import TurnEnvelope
import Mathlib.LinearAlgebra.Lagrange

/-!
The norm of a full-turn difference, divided by its exact cost, is the best
possible weighted uniform error of a polynomial fit on that single string.
-/
noncomputable section
namespace FieldTarget.CylinderThesis.TurnDifference
open Finset

theorem read_sub (f g : ℕ → ℂ) (d n : ℕ) :
    read (fun m => f m - g m) d n = read f d n - read g d n := by
  induction d generalizing n with
  | zero => simp only [read];ring
  | succ d ih => simp only [read,ih];ring

theorem read_poly (q : Polynomial ℂ) {d : ℕ} (hq : q.natDegree ≤ d) (n : ℕ) :
    read (fun m => q.eval (m:ℂ)) d n = 0 := by
  have hp := forget_polynomial (fun _ => (0:ℂ)) q.coeff d n
  have hz := power 0 (Nat.zero_le d) n
  simp only [zero_mul] at hz
  simp only [zero_add,hz] at hp
  simp_rw [Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le hq)]
  exact hp

theorem sample_mode {f : ℕ → ℂ} {n d : ℕ} (a z : ℂ)
    (h : ∀ k ≤ d+1, f (8^k*n) = a * z^k) :
    read f d n = gain z d * a := by
  induction d generalizing a n with
  | zero =>
    have h₀ := h 0 (by omega)
    have h₁ := h 1 (by omega)
    simp only [pow_zero,pow_one,one_mul,mul_one] at h₀ h₁
    simp only [read,gain,h₁,h₀];ring
  | succ d ih =>
    have lo := ih (n:=n) (a:=a) (fun k hk => h k (by omega))
    have hi := ih (n:=8*n) (a:=a*z) (by
      intro k hk
      have t := h (k+1) (by omega)
      rw [pow_succ, mul_assoc, pow_succ'] at t
      rwa [mul_assoc])
    simp only [read,lo,hi,gain];ring

theorem last {f : ℕ → ℂ} {n d : ℕ}
    (hf : read f d n = 0) (h : ∀ k ≤ d, f (8^k*n) = 0) :
    f (8^(d+1)*n) = 0 := by
  induction d generalizing n with
  | zero =>
    have hh := h 0 (by omega)
    simp only [pow_zero,one_mul] at hh
    simp only [read,hh,sub_zero] at hf
    simpa using hf
  | succ d ih =>
    have hs : read f d n = 0 := by
      simpa using sample_mode (f:=f) (d:=d) (n:=n) 0 1
        (fun k hk => by rw [h k hk,zero_mul])
    simp only [read,hs,zero_sub,neg_eq_zero,div_eq_zero_iff] at hf
    have ht := hf.resolve_right (by norm_num)
    rw [pow_succ,mul_assoc]
    refine ih ht ?_
    intro k hk
    rw [←mul_assoc,←pow_succ]
    exact h _ (by omega)

/-- A vanishing difference characterizes exact polynomial data on one string. -/
theorem interpolate_zero {f : ℕ → ℂ} {n d : ℕ}
    (hn : 0 < n) (hf : read f d n = 0) :
    ∃ q : Polynomial ℂ, q.natDegree ≤ d ∧
      ∀ k ≤ d+1, f (8^k*n) = q.eval ((8^k*n:ℕ):ℂ) := by
  let v := fun k : ℕ => ((8^k*n:ℕ):ℂ)
  let y := fun k : ℕ => f (8^k*n)
  let s := range (d+1)
  have hv : Set.InjOn v s := by
    intro i _ j _ he
    change (((8^i*n:ℕ):ℂ)) = ((8^j*n:ℕ):ℂ) at he
    have he' : 8^i*n = 8^j*n := by exact_mod_cast he
    exact (pow_right_strictMono₀ (by norm_num : (1:ℕ) < 8)).injective
      (Nat.eq_of_mul_eq_mul_right hn he')
  let q := Lagrange.interpolate s v y
  have hq : q.natDegree ≤ d := by
    apply Polynomial.natDegree_le_of_degree_le
    simpa [q,s] using Lagrange.degree_interpolate_le y hv
  have init (k : ℕ) (hk : k ≤ d) : f (8^k*n) = q.eval ((8^k*n:ℕ):ℂ) :=
    (Lagrange.eval_interpolate_at_node y hv (mem_range.mpr (Nat.lt_succ_of_le hk))).symm
  refine ⟨q,hq,?_⟩
  intro k hk
  rcases Nat.eq_or_lt_of_le hk with he|hl
  · rw [he]
    apply sub_eq_zero.mp
    exact last (f:=fun m => f m - q.eval (m:ℂ)) (n:=n) (d:=d)
      (by rw [read_sub,hf,read_poly q hq,sub_zero]) (fun j hj => sub_eq_zero.mpr (init j hj))
  · exact init k (by omega)

theorem minimax_lower (f : ℕ → ℂ) {n d : ℕ} {r E : ℝ} (hr : 0 < r)
    (q : Polynomial ℂ) (hq : q.natDegree ≤ d)
    (h : ∀ k ≤ d+1, ‖f (8^k*n) - q.eval ((8^k*n:ℕ):ℂ)‖ ≤ E*r^k) :
    ‖read f d n‖ / cost r d ≤ E := by
  have t := norm_read (f:=fun m => f m - q.eval (m:ℂ)) hr.le h
  rw [read_sub,read_poly q hq,sub_zero] at t
  exact (div_le_iff₀ (cost_pos hr.le d)).mpr t

theorem minimax_attained (f : ℕ → ℂ) {n d : ℕ} {r : ℝ} (hr : 0 < r) (hn : 0 < n) :
    ∃ q : Polynomial ℂ, q.natDegree ≤ d ∧
      ∀ k ≤ d+1, f (8^k*n) - q.eval ((8^k*n:ℕ):ℂ) =
        -(read f d n / (cost r d:ℂ)) * (-(r:ℂ))^k := by
  let a := -(read f d n / (cost r d:ℂ))
  let v := fun k : ℕ => 8^k*n
  have hv : Function.Injective v := by
    intro i j he
    exact (pow_right_strictMono₀ (by norm_num : (1:ℕ) < 8)).injective
      (Nat.eq_of_mul_eq_mul_right hn he)
  let e := fun m => a * (-(r:ℂ))^(Function.invFun v m)
  have he (k : ℕ) : e (8^k*n) = a * (-(r:ℂ))^k := by
    change a * (-(r:ℂ))^(Function.invFun v (v k)) = _
    rw [Function.leftInverse_invFun hv k]
  have hz : read (fun m => f m - e m) d n = 0 := by
    rw [read_sub,sample_mode a (-(r:ℂ)) (fun k _ => he k),sharp]
    have hc : (cost r d:ℂ) ≠ 0 := by exact_mod_cast (cost_pos hr.le d).ne'
    unfold a
    field_simp
    ring
  obtain ⟨q,hq,h⟩ := interpolate_zero hn hz
  refine ⟨q,hq,?_⟩
  intro k hk
  have hh := h k hk
  rw [he k] at hh
  rw [←hh]
  change _ = a * _
  ring

#print axioms interpolate_zero
#print axioms minimax_lower
#print axioms minimax_attained
end FieldTarget.CylinderThesis.TurnDifference
