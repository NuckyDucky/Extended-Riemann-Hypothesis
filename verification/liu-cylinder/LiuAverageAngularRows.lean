import LiuAverageAngularLog

noncomputable section
namespace FieldTarget.LiuAverage.Angular
open Finset Real

theorem midpoint_abs (B : ℕ) (z : Point) : |midpoint B z| ≤ 1 := by
  have hl : (code B z:ℝ)+1 ≤ 2^B := by exact_mod_cast Nat.succ_le_of_lt (code_lt B z)
  unfold midpoint
  rw [abs_le]
  constructor <;> field_simp <;> linarith [Nat.cast_nonneg (α:=ℝ) (code B z)]

theorem density_midpoint (B : ℕ) {X : ℕ} {p : Nat.Primes} {z : Point}
    (hz : z ∈ annulus X) (hn : N z = p.val) (hX : 0 < X) :
    |2 * midpoint B z * density p - cosine z| ≤ 1/2^B + 1/X := by
  have hx : (0:ℝ) < X := by exact_mod_cast hX
  have hp : (X:ℝ) < p.val := by exact_mod_cast ((mem_annulus.mp hz).2.1.trans_eq hn)
  have hp' : (0:ℝ) < p.val := hx.trans hp
  have he : 2 * midpoint B z * density p - cosine z =
      (midpoint B z - cosine z) - midpoint B z / p.val := by
    rw [density]
    field_simp
    ring
  rw [he]
  refine (abs_sub _ _).trans (add_le_add (midpoint_error B (hn.symm ▸ p.property.pos)) ?_)
  rw [abs_div,abs_of_pos hp']
  exact (div_le_div_of_nonneg_right (midpoint_abs B z) hp'.le).trans (one_div_le_one_div_of_le hx hp.le)

/-- A signed log computed solely by cleaned gcds of central binomial rows.
The prime list P and its chosen sector points z occur only in the comparison.
Neither needs to be supplied to signedLog. -/
theorem averaged {X L k n : ℕ} {P : Finset Nat.Primes} (hc : Covers X P)
    (z : Nat.Primes → Point) (hz : ∀ p ∈ P, z p ∈ annulus X ∧ N (z p) = p.val)
    (B : ℕ) (hX : 0 < X) (hL : 0 < L)
    (hw : ∀ p ∈ P, p.val ≠ 2 ∧ 2*(n+k*L) < p.val^2) :
    |2 * avg L (fun m => signedLog B X m.centralBinom) k n -
      ∑ p ∈ P, log p.val * cosine (z p)| ≤
      (2 * ((2 * (X:ℝ))/L)^k + 1/2^B + 1/X) * (X * log 4) := by
  let x (p : Nat.Primes) := log p.val * midpoint B (z p)
  have hlog (p : Nat.Primes) : 0 ≤ log p.val :=
    log_nonneg (by exact_mod_cast p.property.one_lt.le)
  have he : avg L (fun m => signedLog B X m.centralBinom) k n =
      avg L (row dottieHeight P x) k n := by
    apply avg_congr
    intro j _ hj
    rw [signedLog_eq hc,row,decode_eq dottie_pos.ne']
    apply sum_congr rfl
    intro p hp
    have hval : j.centralBinom.factorization p.val ≤ 1 :=
      Nat.factorization_choose_le_one (by have := (hw p hp).2; omega : 2*j < p.val^2)
    rw [signed_at p.property (hz p hp).1 (hz p hp).2]
    simp only [x,p.property.dvd_iff_one_le_factorization (Nat.centralBinom_pos j).ne']
    split
    · simp [show j.centralBinom.factorization p.val = 1 by omega]
    · simp [show j.centralBinom.factorization p.val = 0 by omega]
  rw [he]
  have ha : |avg L (row dottieHeight P x) k n - ∑ p ∈ P, x p * density p| ≤
      ((2 * (X:ℝ))/L)^k * (X * log 4) := by
    apply (row_error dottie_pos.ne' hL k n P x hw).trans
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (total_log hc) (by positivity))
    rw [mul_sum]
    apply sum_le_sum
    intro p hp
    have hu : (p.val:ℝ) ≤ 2*X := by
      exact_mod_cast ((covers_iff X P).mp hc p |>.mp hp).2.1
    unfold x
    rw [abs_mul,abs_of_nonneg (hlog p),mul_comm _ (log _)]
    exact mul_le_mul (mul_le_of_le_one_right (hlog p) (midpoint_abs _ _))
      (pow_le_pow_left₀ (by positivity) (div_le_div_of_nonneg_right hu (by positivity)) k)
      (by positivity) (hlog p)
  have hb : |2 * (∑ p ∈ P, x p * density p) - ∑ p ∈ P, log p.val * cosine (z p)| ≤
      (1/2^B + 1/(X:ℝ)) * (X * log 4) := by
    rw [mul_sum,← sum_sub_distrib]
    refine le_trans (abs_sum_le_sum_abs _ _) (le_trans ?_
      (mul_le_mul_of_nonneg_left (total_log hc) (by positivity)))
    rw [mul_sum]
    apply sum_le_sum
    intro p hp
    rw [show 2 * (x p * density p) - log p.val * cosine (z p) =
      (2 * midpoint B (z p) * density p - cosine (z p)) * log p.val by unfold x; ring,
      abs_mul, abs_of_nonneg (hlog p)]
    exact mul_le_mul_of_nonneg_right (density_midpoint B (hz p hp).1 (hz p hp).2 hX) (hlog p)
  rw [abs_le] at ha hb ⊢
  constructor <;> linarith

end FieldTarget.LiuAverage.Angular
end
#print axioms FieldTarget.LiuAverage.Angular.averaged
