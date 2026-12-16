import CylinderRankSelector
import Mathlib.LinearAlgebra.Lagrange

/-! Interpolate each subset weight on the actual Newton orders 3kt−1.
On a fixed finite prime set a signed sum of the readings, squared after
combination, realizes every nonnegative weight. A nonnegative mixture
of the separate squares has a support restriction. -/
noncomputable section
namespace FieldTarget.RankPaint
open Finset Newton Polynomial
open scoped Classical

def order (t k : ℕ) := 3*(k+1)*t-1

def site (t : ℕ) (p : Nat.Primes) := logp p ^ (3*t)
def amplitude (a : ℝ) (t : ℕ) (p : Nat.Primes) :=
  site t p * Real.exp (-a * logp p / 2)

theorem log_strict (p : Nat.Primes) : 0 < logp p :=
  (Real.log_pos (by norm_num : (1:ℝ) < 2)).trans_le (logp_two p)

theorem injective_site {t : ℕ} (ht : 0 < t) : Function.Injective (site t) := by
  intro p q he
  have hp : 0 < (p.val:ℝ) := by exact_mod_cast p.property.pos
  have hq : 0 < (q.val:ℝ) := by exact_mod_cast q.property.pos
  have h := (pow_left_inj₀ (logp_pos p) (logp_pos q) (by omega : 3*t ≠ 0)).mp he
  have hv : (p.val:ℝ) = q.val := Real.log_injOn_pos hp hq h
  exact Subtype.ext (by exact_mod_cast hv)

theorem amplitude_pos (a : ℝ) (t : ℕ) (p : Nat.Primes) :
    0 < amplitude a t p :=
  mul_pos (pow_pos (log_strict p) _) (Real.exp_pos _)

theorem restore (a : ℝ) {t : ℕ} (ht : 0 < t) (k : ℕ) (p : Nat.Primes) :
    ((order t k).factorial:ℝ) * reading a (order t k) p =
      amplitude a t p * site t p ^ k := by
  have he : order t k + 1 = 3*t + 3*t*k := by
    unfold order
    rw [Nat.sub_add_cancel (show 1 ≤ 3*(k+1)*t from by exact Nat.one_le_iff_ne_zero.mpr (by positivity))]
    ring
  have hf : ((order t k).factorial:ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero _
  rw [reading,Newton.monomial,amplitude,site,← pow_mul]
  calc
    _ = logp p ^ (order t k + 1) * Real.exp (-a * logp p / 2) := by
      rw [pow_succ]; field_simp
    _ = _ := by rw [he,pow_add]; ring

def mix (a : ℝ) (t : ℕ) (P : ℝ[X]) (p : Nat.Primes) : ℝ :=
  ∑ k ∈ range (P.natDegree+1),
    P.coeff k * ((order t k).factorial:ℝ) * reading a (order t k) p

theorem mix_eval (a : ℝ) {t : ℕ} (ht : 0 < t) (P : ℝ[X]) (p : Nat.Primes) :
    mix a t P p = P.eval (site t p) * amplitude a t p := by
  rw [mix,eval_eq_sum_range,sum_mul]
  refine sum_congr rfl fun k _ => ?_
  rw [mul_assoc,restore a ht]
  ring

def recover (a : ℝ) (t : ℕ) (F : Finset Nat.Primes) (w : Nat.Primes → ℝ) : ℝ[X] :=
  Lagrange.interpolate F (site t) (fun p => Real.sqrt (w p) / amplitude a t p)

theorem recover_eval (a : ℝ) {t : ℕ} (ht : 0 < t) {F : Finset Nat.Primes}
    (w : Nat.Primes → ℝ) {p : Nat.Primes} (hp : p ∈ F) :
    mix a t (recover a t F w) p = Real.sqrt (w p) := by
  rw [mix_eval a ht,recover,Lagrange.eval_interpolate_at_node _
    (injective_site ht).injOn hp,div_mul_cancel₀ _ (amplitude_pos a t p).ne']

theorem recovered_energy (a : ℝ) {t : ℕ} (ht : 0 < t) {F : Finset Nat.Primes}
    (w : Nat.Primes → ℝ) (hw : ∀ p, 0 ≤ w p) {p : Nat.Primes} (hp : p ∈ F) :
    energy (mix a t (recover a t F w) p) = w p := by
  rw [energy_eq,recover_eval a ht w hp,Real.sq_sqrt (hw p)]

theorem reading_pos (a : ℝ) (j : ℕ) (p : Nat.Primes) : 0 < reading a j p := by
  have h := log_strict p
  unfold reading Newton.monomial
  positivity

/-- A single vanishing entry forces a nonnegative mixture of the
individual energies to vanish identically. -/
theorem diagonal_zero {ι : Type*} (s : Finset ι) (j : ι → ℕ) (a : ℝ)
    (c : ι → ℝ) (hc : ∀ i ∈ s, 0 ≤ c i) (p : Nat.Primes)
    (hp : ∑ i ∈ s, c i * energy (reading a (j i) p) = 0) (q : Nat.Primes) :
    ∑ i ∈ s, c i * energy (reading a (j i) q) = 0 := by
  have pos (i : ι) : 0 < energy (reading a (j i) p) := by
    rw [energy_eq]; exact sq_pos_of_pos (reading_pos a _ p)
  have hall := (sum_eq_zero_iff_of_nonneg fun i hi => mul_nonneg (hc i hi) (pos i).le).mp hp
  refine sum_eq_zero fun i hi => ?_
  rw [(mul_eq_zero.mp (hall i hi)).resolve_right (pos i).ne',zero_mul]

end FieldTarget.RankPaint
open FieldTarget.RankPaint
#print axioms recover_eval
#print axioms recovered_energy
#print axioms diagonal_zero
