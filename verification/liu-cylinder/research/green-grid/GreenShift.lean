import SexticTraceArea

/-! Exact dilation of the discriminant −23 sextic reading.
The geometric factor is explicit. The changing arithmetic sum is retained. -/
namespace GreenShift
open Finset FieldTarget DyadicPrimeWindow SuperZetaResearch.LiuComparison
noncomputable section

def rho (t : ℝ) := Real.exp (-t / 2)
def A (u : ℝ) := window discriminant23PrimeLogWeight (Real.exp u)

/-- Integer indices of the pulse. The arithmetic weights vanish off the
unramified primes. The lower endpoint is included, the upper one excluded. -/
def active (u : ℝ) := (range (⌊Real.exp u⌋₊ + 1)).filter
  (fun n : ℕ => Real.exp u / 2 ≤ (n : ℝ) ∧ (n : ℝ) < Real.exp u)

theorem A_sum (u : ℝ) :
    A u = ∑ n ∈ active u, discriminant23PrimeLogWeight n :=
  window_eq_sum _ (Real.exp_pos u).le

private theorem split (s t : Finset ℕ) (w : ℕ → ℝ) :
    ∑ n ∈ s, w n = (∑ n ∈ s \ t, w n) + ∑ n ∈ s ∩ t, w n := by
  have hd : Disjoint (s \ t) (s ∩ t) := by
    exact disjoint_left.mpr fun _ h k => (mem_sdiff.mp h).2 (mem_inter.mp k).2
  rw [← sum_union hd]
  have he : s \ t ∪ (s ∩ t) = s := by
    ext n
    simp only [mem_union, mem_inter, mem_sdiff]
    tauto
  rw [he]

theorem change (u t : ℝ) :
    A (u+t) - A u =
      (∑ n ∈ active (u+t) \ active u, discriminant23PrimeLogWeight n) -
      ∑ n ∈ active u \ active (u+t), discriminant23PrimeLogWeight n := by
  rw [A_sum, A_sum, split (active (u+t)) (active u), split (active u) (active (u+t)),
    inter_comm (active u) (active (u+t))]
  ring

theorem rho_pos (t : ℝ) : 0 < rho t := Real.exp_pos _

theorem rho_lt_one {t : ℝ} (ht : 0 < t) : rho t < 1 := by
  rw [rho, Real.exp_lt_one_iff]
  linarith

theorem shift (u t : ℝ) :
    exactTraceReading (u+t) = rho t * exactTraceReading u +
      rho t * Real.exp (-u/2) * (A (u+t) - A u) := by
  have e (v : ℝ) : exactTraceReading v = A v * Real.exp (-v/2) := by
    rw [exactTraceReading_eq, logWindow, A, show -(1/2:ℝ)*v = -v/2 by ring]
  rw [e, e, show -(u+t)/2 = -u/2 + -t/2 by ring, Real.exp_add, rho]
  ring

theorem abs_error (u t : ℝ) :
    |exactTraceReading (u+t) - rho t * exactTraceReading u| =
      rho t * Real.exp (-u/2) * |A (u+t) - A u| := by
  rw [shift, add_sub_cancel_left, abs_mul,
    abs_of_pos (mul_pos (rho_pos t) (Real.exp_pos _))]

theorem iterate (u t : ℝ) (k : ℕ) :
    exactTraceReading (u+k*t) = rho t ^ k * exactTraceReading u +
      rho t ^ k * Real.exp (-u/2) * (A (u+k*t) - A u) := by
  have e : rho (k*t) = rho t ^ k := by
    unfold rho
    rw [show -(k*t)/2 = (k:ℝ)*(-t/2) by ring, Real.exp_natCast_mul]
  rw [shift, e]

theorem iterate_abs_error (u t : ℝ) (k : ℕ) :
    |exactTraceReading (u+k*t) - rho t ^ k * exactTraceReading u| =
      rho t ^ k * Real.exp (-u/2) * |A (u+k*t) - A u| := by
  rw [iterate, add_sub_cancel_left, abs_mul,
    abs_of_pos (mul_pos (pow_pos (rho_pos t) k) (Real.exp_pos _))]

#print axioms iterate_abs_error
#print axioms A_sum
#print axioms change
#print axioms rho_pos
#print axioms rho_lt_one
#print axioms shift
#print axioms abs_error
#print axioms iterate
end
end GreenShift
