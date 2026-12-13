import Batteries.Tactic.OpenPrivate
import OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Round.Mesh
import SquareSeparation
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# A square mesh for the prime cylinder

The left endpoints are logarithms of rational squares. Distinct prime
labels cannot collide, since multiplying each by a square preserves its
odd valuation at precisely that prime. The mesh is fixed before the
prime sample and the translation. We use the mesh interface of OpenAI math, Primes/Round and the
integer gap proved in SquareSeparation.
-/
namespace FieldTarget.SquareMesh
open Real
open OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Round
open FieldTarget.SquareSeparation
noncomputable section

theorem no_collision (p q : Nat.Primes) {a b : ℕ} (ha : 0 < a) (hb : 0 < b)
    (h : p.val * b^2 = q.val * a^2) : p = q := by
  by_contra hn
  have hpq : q.val ≠ p.val := fun he => hn (Nat.Primes.coe_nat_injective he.symm)
  have h' := congrArg (fun n : ℕ => n.factorization p.val) h
  rw [Nat.factorization_mul p.property.ne_zero (by positivity),
    Nat.factorization_mul q.property.ne_zero (by positivity),
    Nat.factorization_pow, Nat.factorization_pow,
    p.property.factorization, q.property.factorization] at h'
  simp [Ne.symm hpq] at h'
  omega

private def node (C x : ℝ) : ℕ := ⌈C * exp (x/2)⌉₊

private theorem node_info {C x : ℝ} (hc : 0 < C) (hx : 0 ≤ x) :
    0 < node C x ∧ x ≤ 2 * (log (node C x) - log C) ∧
    2 * (log (node C x) - log C) ≤ x + 2/C := by
  let y := C * exp (x/2)
  have hy : 0 < y := by unfold y; positivity
  have hc' : C ≤ y := by
    exact le_mul_of_one_le_right hc.le (Real.one_le_exp_iff.mpr (by positivity))
  have hl : y ≤ (node C x : ℝ) := Nat.le_ceil _
  have hu : (node C x : ℝ) < y + 1 := Nat.ceil_lt_add_one hy.le
  have ha := hy.trans_le hl
  have hlog : log y = log C + x/2 := by unfold y; rw [log_mul hc.ne' (exp_pos _).ne', log_exp]
  have hratio := Real.log_le_sub_one_of_pos (div_pos ha hy)
  rw [Real.log_div ha.ne' hy.ne'] at hratio
  have h2 : (node C x : ℝ)/y ≤ 1 + 1/C := by
    apply le_trans (div_le_div_of_nonneg_right hu.le hy.le)
    rw [add_div, div_self hy.ne']
    exact add_le_add_right (one_div_le_one_div_of_le hc hc') _
  exact ⟨by exact_mod_cast ha, by linarith [log_le_log hy hl], by rw [show 2/C = 2*(1/C) by ring]; linarith⟩

/-- A common arithmetic grid works for every bounded sample and every log origin. -/
theorem make {q U δ : ℝ} {N : ℕ} (hq : 2 ≤ q) (hn : 0 < (N : ℝ))
    (hU : 27*q^2*Real.log q < U)
    (hr : (N:ℝ)*(U*U)*(18*δ) ≤ (Real.log q / N / 2) / N) :
    ∃ g : Mesh (Real.log q) N, ∀ (P : Finset Nat.Primes) (X : ℝ),
    (∀ p ∈ P, (p.val:ℝ) ≤ U) →
    g.Disperses P (fun p => Real.log p.val - Real.log X) δ := by
  have hN : 0 < N := by exact_mod_cast hn
  have hn1 : 1 ≤ (N:ℝ) := by exact_mod_cast hN
  have hq0 : 0 < q := by linarith
  have hb : 1/2 ≤ log q := by
    have h2 := one_sub_inv_le_log_of_pos (by norm_num : (0:ℝ) < 2)
    exact le_trans (by norm_num at h2; linarith : (1:ℝ)/2 ≤ log 2) (log_le_log (by norm_num) hq)
  have hb0 : 0 < log q := by linarith
  have hu : 0 < U := lt_trans (by positivity) hU
  let d := log q / N
  let C := 8 * (N:ℝ)
  have hc : 0 < C := by unfold C; positivity
  have hd : 0 < d := by unfold d; positivity
  have hdel : 2/C ≤ d/2 := by unfold C d; field_simp; linarith
  let a (i : ℕ) := node C (i*d)
  let cut (i : ℕ) : ℝ := if i < N then 2 * (log (a i) - log C) else log q
  have pos (i : ℕ) : 0 < a i := (node_info hc (by positivity : 0 ≤ (i:ℝ)*d)).1
  have near (i : ℕ) (hi : i ≤ N) : i*d ≤ cut i ∧ cut i ≤ i*d+d/2 := by
    rcases hi.lt_or_eq with hi | hi
    · simp only [cut, ite_eq_left hi]
      obtain ⟨_,hl,h⟩ := node_info hc (by positivity : 0 ≤ (i:ℝ)*d)
      exact ⟨hl,h.trans (by linarith)⟩
    · subst i
      simp only [cut, lt_self_iff_false, ite_false]
      rw [show (N:ℝ)*d = log q by unfold d; field_simp]
      exact ⟨le_rfl,le_add_of_nonneg_right (by positivity)⟩
  have width (i : Fin N) : cut (i.val+1) - cut i.val ∈ Set.Icc (d/2) (2*d) := by
    have x := near i i.isLt.le
    have y := near (i.val+1) i.isLt
    push_cast at y
    constructor <;> linarith
  have mon : Monotone cut := by
    apply monotone_nat_of_le_succ
    intro n
    by_cases h : n < N
    · have hh := (width ⟨n,h⟩).1
      exact sub_nonneg.mp ((by positivity : 0 ≤ d/2).trans hh)
    · simp [cut,h,show ¬ n+1 < N by omega]
  have hz : cut 0 = 0 := by
    have hC : ⌈C⌉₊ = 8*N := by
      rw [show C = ((8*N : ℕ):ℝ) by unfold C; push_cast; rfl, Nat.ceil_natCast]
    simp [cut,hN,a,node,hC,C]
  let g : Mesh (log q) N := ⟨hb0,hN,cut,hz,by simp [cut],mon,width⟩
  have upper (i : Fin N) : (a i.val:ℝ) ≤ 9*N*q := by
    have hix : (i.val:ℝ)*d ≤ log q := (mul_le_mul_of_nonneg_right
        (Nat.cast_le.mpr i.isLt.le) hd.le).trans_eq (by unfold d; field_simp)
    have hex : exp (i.val*d/2) ≤ q := by
      rw [← Real.le_log_iff_exp_le hq0]
      linarith
    have hva := Nat.ceil_lt_add_one (mul_nonneg hc.le (exp_pos (i.val*d/2)).le)
    change (a i.val:ℝ) < _ at hva
    have huq : 1 ≤ (N:ℝ)*q := one_le_mul_of_one_le_of_one_le hn1 (by linarith)
    have hm := mul_le_mul_of_nonneg_left hex hc.le
    unfold C at hm hva
    linarith only [hm,hva,huq]
  have gap : 6*δ < 1 / (U * (9*N*q)^2) := by
    rw [lt_div_iff₀ (by positivity)]
    have hv : 27*q^2*log q < 2*N*U := by nlinarith
    have hm := mul_le_mul_of_nonneg_right hr (by positivity : 0 ≤ 27*(N:ℝ)*q^2/U)
    apply lt_of_le_of_lt (b := (log q / N / 2 / N) * (27*(N:ℝ)*q^2/U))
    · apply le_trans _ hm
      field_simp
      ring_nf
      exact le_rfl
    · field_simp
      linarith
  refine ⟨g,?_⟩
  intro P X h t k p hp r hr' i j hi hj
  by_contra hne
  have ub (p : Nat.Primes) (hp : p ∈ P) (i : Fin N) :
      ((p.val * (a i.val)^2 : ℕ) : ℝ) ≤ U * (9*N*q)^2 := by
    push_cast
    gcongr
    · exact h p hp
    · exact upper i
  have sep := integer_gap (Nat.mul_pos p.property.pos (pow_pos (pos j.val) 2))
    (Nat.mul_pos r.property.pos (pow_pos (pos i.val) 2)) (ub p hp j) (ub r hr' i)
    (fun he => hne (no_collision p r (pos i.val) (pos j.val) he))
  have he (p : Nat.Primes) (i : Fin N) :
      log ((p.val * (a i.val)^2 : ℕ) : ℝ) =
      log p.val + 2 * log (a i.val) := by
    have hp0 := p.property.pos
    have hi0 := pos i.val
    push_cast
    rw [log_mul (by positivity) (by positivity),log_pow]
    norm_num
  rw [he, he] at sep
  have left (i : Fin N) : g.left i k = 2*(log (a i.val)-log C) + k*log q := by
    simp [Mesh.left,g,cut,i.isLt]
  rw [left] at hi hj
  exact (gap.trans_le sep).not_ge (abs_le.mpr (by
    rw [abs_le] at hi hj
    constructor <;> linarith only [hi,hj]))

end
end FieldTarget.SquareMesh

#print axioms FieldTarget.SquareMesh.no_collision
#print axioms FieldTarget.SquareMesh.make
