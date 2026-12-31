import Mathlib.Analysis.Complex.Basic
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! A finite shift filter after Lin Tao, 2612.13378v1, Thm 1, (7)–(10).
The list preserves multiplicities. No assumption on the unseen tail of a signal. -/
open Finset
noncomputable section
namespace E31.Tao

def run : List ℂ → (ℕ → ℂ) → ℕ → ℂ
  | [], f, n => f n
  | z::zs, f, n => run zs f (n+1) - z * run zs f n

def eval (zs : List ℂ) (w : ℂ) : ℂ := (zs.map fun z => w-z).prod
def cost (zs : List ℂ) : ℝ := (zs.map fun z => 1+‖z‖).prod

theorem cost_pos (zs : List ℂ) : 0 < cost zs := by
  induction zs with
  | nil => simp [cost]
  | cons z zs ih =>
    change 0 < (1+‖z‖)*cost zs
    positivity

theorem run_add (zs : List ℂ) (f g : ℕ → ℂ) (n : ℕ) :
    run zs (fun k => f k + g k) n = run zs f n + run zs g n := by
  induction zs generalizing n with
  | nil => rfl
  | cons z zs ih => simp only [run, ih]; ring

theorem run_sum {ι : Type*} (zs : List ℂ) (s : Finset ι) (f : ι → ℕ → ℂ) (n : ℕ) :
    run zs (fun k => ∑ i ∈ s, f i k) n = ∑ i ∈ s, run zs (f i) n := by
  induction zs generalizing n with
  | nil => rfl
  | cons z zs ih => simp only [run, ih, mul_sum, sum_sub_distrib]

theorem run_mode (zs : List ℂ) (b w : ℂ) (n : ℕ) :
    run zs (fun k => b * w^k) n = b * w^n * eval zs w := by
  induction zs generalizing n with
  | nil => simp [run,eval]
  | cons z zs ih =>
    rw [run, ih, ih, pow_succ]
    change _ = _ * ((w-z)*eval zs w)
    ring

theorem eval_root {zs : List ℂ} {z : ℂ} (h : z ∈ zs) : eval zs z = 0 := by
  induction zs with
  | nil => simp at h
  | cons w zs ih =>
    change (z-w)*eval zs z = 0
    rcases List.mem_cons.mp h with rfl | h
    · simp
    · rw [ih h, mul_zero]

def signal {ι : Type*} (s : Finset ι) (b z : ι → ℂ) (r w : ℂ) (k : ℕ) :=
  r*w^k + ∑ i ∈ s, b i * z i ^ k

theorem isolate {ι : Type*} (zs : List ℂ) (s : Finset ι) (b z : ι → ℂ)
    (hz : ∀ i ∈ s, z i ∈ zs) (r w : ℂ) (n : ℕ) :
    run zs (signal s b z r w) n = r*w^n*eval zs w := by
  unfold signal
  rw [run_add, run_mode, run_sum zs s (fun i k => b i * z i ^ k)]
  refine add_eq_left.mpr (sum_eq_zero (fun i hi => ?_))
  rw [run_mode, eval_root (hz i hi), mul_zero]

theorem run_bound (zs : List ℂ) (f : ℕ → ℂ) (n : ℕ) {M : ℝ}
    (h : ∀ k ≤ zs.length, ‖f (n+k)‖ ≤ M) :
    ‖run zs f n‖ ≤ M * cost zs := by
  induction zs generalizing n with
  | nil => simpa [run,cost] using h 0 le_rfl
  | cons z zs ih =>
    have h0 := ih n (fun k hk => h k (by simp; omega))
    have h1 := ih (n+1) (fun k hk => by
      rw [show n+1+k = n+(k+1) by omega]
      exact h (k+1) (by simp; omega))
    rw [run]
    refine (norm_sub_le _ _).trans ?_
    rw [norm_mul]
    refine (add_le_add h1 (mul_le_mul_of_nonneg_left h0 (norm_nonneg z))).trans ?_
    change _ ≤ M * ((1+‖z‖)*cost zs)
    exact le_of_eq (by ring)

theorem certificate {ι : Type*} (zs : List ℂ) (s : Finset ι) (b z : ι → ℂ)
    (hz : ∀ i ∈ s, z i ∈ zs) (r w : ℂ) {M : ℝ}
    (h : ∀ k ≤ zs.length, ‖signal s b z r w k‖ ≤ M) :
    ‖r‖ * ‖eval zs w‖ ≤ M * cost zs := by
  have he := run_bound zs (signal s b z r w) 0 (M := M)
    (fun k hk => by simpa using h k hk)
  simpa only [isolate zs s b z hz r w, pow_zero, mul_one, norm_mul] using he

theorem separation (zs : List ℂ) (w : ℂ) {q : ℝ} (hq : 0 ≤ q)
    (h : ∀ z ∈ zs, q * (1+‖z‖) ≤ ‖w-z‖) :
    q ^ zs.length * cost zs ≤ ‖eval zs w‖ := by
  induction zs with
  | nil => simp [cost,eval]
  | cons z zs ih =>
    have h0 := h z (by simp)
    have h1 := ih (fun x hx => h x (List.mem_cons_of_mem z hx))
    change q ^ (zs.length+1) * ((1+‖z‖) * cost zs) ≤ ‖(w-z) * eval zs w‖
    rw [norm_mul, pow_succ]
    have hp := cost_pos zs
    exact (le_of_eq (by ring : q ^ zs.length * q * ((1+‖z‖) * cost zs) =
      q * (1+‖z‖) * (q ^ zs.length * cost zs))).trans
      (mul_le_mul h0 h1 (by positivity) (norm_nonneg _))

theorem noisy_disk {ι : Type*} (zs : List ℂ) (s : Finset ι) (b z : ι → ℂ)
    (hz : ∀ i ∈ s, z i ∈ zs) (r : ℂ) {ρ M ε : ℝ} (hρ : 0 ≤ ρ) (hρ' : ρ ≤ 1)
    (hb : ∀ x ∈ zs, ‖x‖ ≤ ρ) (Y : ℕ → ℂ)
    (hY : ∀ k ≤ zs.length, ‖Y k‖ ≤ M)
    (hε : ∀ k ≤ zs.length, ‖signal s b z r 1 k - Y k‖ ≤ ε) :
    ‖r‖ * ((1-ρ)/(1+ρ))^zs.length ≤ M+ε := by
  have hp : 0 < 1+ρ := by positivity
  have hq : 0 ≤ (1-ρ)/(1+ρ) := div_nonneg (by linarith) hp.le
  have hsep := separation zs 1 hq (fun x hx => by
    have hn := hb x hx
    calc
      _ ≤ (1-ρ)/(1+ρ) * (1+ρ) := mul_le_mul_of_nonneg_left (by linarith) hq
      _ = 1-ρ := div_mul_cancel₀ _ hp.ne'
      _ ≤ ‖(1 : ℂ) - x‖ := by simpa using
          (le_trans (show (1:ℝ)-ρ ≤ ‖(1:ℂ)‖-‖x‖ by rw [norm_one]; linarith)
            (norm_sub_norm_le (1:ℂ) x)))
  apply le_of_mul_le_mul_right _ (cost_pos zs)
  rw [mul_assoc]
  apply (mul_le_mul_of_nonneg_left hsep (norm_nonneg r)).trans
  apply certificate zs s b z hz r 1
  intro k hk
  have h := (norm_add_le (Y k) (signal s b z r 1 k - Y k)).trans
    (add_le_add (hY k hk) (hε k hk))
  simpa using h

/-- Binomial basis for a Jordan chain, valid even for a root at zero. -/
def jet (z : ℂ) (j n : ℕ) : ℂ := (n.choose j : ℂ)*z^(n-j)

theorem jet_lower (z : ℂ) (j n : ℕ) :
    jet z (j+1) (n+1) - z * jet z (j+1) n = jet z j n := by
  unfold jet
  rw [Nat.choose_succ_succ', Nat.cast_add, Nat.add_sub_add_right]
  by_cases h : j < n
  · rw [show n-j = n-(j+1)+1 by omega, pow_succ]
    ring
  · rw [Nat.choose_eq_zero_of_lt (show n < j+1 by omega)]
    simp

theorem run_cons_right (zs : List ℂ) (z : ℂ) (f : ℕ → ℂ) (n : ℕ) :
    run (z::zs) f n = run zs (fun k => f (k+1) - z*f k) n := by
  induction zs generalizing n with
  | nil => rfl
  | cons w zs ih =>
    simp only [run]
    rw [← ih, ← ih, run, run]
    ring

theorem jet_zero (z : ℂ) (j n : ℕ) :
    run (List.replicate (j+1) z) (jet z j) n = 0 := by
  induction j with
  | zero => simp [run,jet,pow_succ,mul_comm]
  | succ j ih =>
    rw [List.replicate_succ, run_cons_right]
    simp_rw [jet_lower]
    exact ih

theorem jet_expand (z w : ℂ) {n d : ℕ} (h : n ≤ d) :
    (∑ j ∈ range (d+1), (w-z)^j * jet z j n) = w^n := by
  calc
    _ = ∑ j ∈ range (n+1), (w-z)^j * jet z j n := by
      symm
      refine sum_subset (range_mono (Nat.succ_le_succ h)) ?_
      intro j _ hj
      rw [mem_range] at hj
      simp [jet, Nat.choose_eq_zero_of_lt (show n < j by omega)]
    _ = ((w-z)+z)^n := by
      rw [add_pow]
      refine sum_congr rfl (fun j _ => ?_)
      unfold jet
      ring
    _ = _ := by rw [sub_add_cancel]

/-- A confluent order-d nuisance can give exactly alternating measurements
on 0,...,d at the sharp disk constant when z is real in [0,1). -/
theorem alternating (z : ℂ) (hz : z ≠ 1) (d : ℕ) {n : ℕ} (h : n ≤ d) :
    let r := (-1-z)^d / (1-z)^d
    r + (∑ j ∈ range d, ((-1-z)^j-r*(1-z)^j) * jet z j n) = (-1:ℂ)^n := by
  let r := (-1-z)^d / (1-z)^d
  have hr : (-1-z)^d - r*(1-z)^d = 0 :=
    sub_eq_zero.mpr (div_mul_cancel₀ _ (pow_ne_zero d (sub_ne_zero.mpr hz.symm))).symm
  have e : (∑ j ∈ range (d+1), ((-1-z)^j-r*(1-z)^j)*jet z j n) = (-1:ℂ)^n-r := by
    simp_rw [sub_mul, mul_assoc r]
    rw [sum_sub_distrib, ← mul_sum, jet_expand z (-1) h, jet_expand z 1 h, one_pow, mul_one]
  rw [sum_range_succ, hr, zero_mul, add_zero] at e
  change r + _ = _
  rw [e, add_sub_cancel]

theorem jet_many (z : ℂ) {j d : ℕ} (h : j < d) (n : ℕ) :
    run (List.replicate d z) (jet z j) n = 0 := by
  induction d, h using Nat.le_induction generalizing n with
  | base => exact jet_zero z j n
  | succ k _ ih => rw [List.replicate_succ, run, ih, ih, mul_zero, sub_zero]

#print axioms jet_many
#print axioms alternating
#print axioms isolate
#print axioms run_bound
#print axioms certificate
#print axioms noisy_disk
#print axioms jet_zero
end E31.Tao
