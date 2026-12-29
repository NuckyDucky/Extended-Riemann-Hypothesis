import LiuAverageAngularUniform

/-! Exact prefix and adjacent contrast before any box average. -/
noncomputable section
namespace FieldTarget.EarlyBand
open Finset Real LiuAverage LiuAverage.Angular
open scoped Classical

variable {X n : ℕ} {P : Finset Nat.Primes} {H : ℝ}
def Band (X : ℕ) (P : Finset Nat.Primes) :=
  ∀ q ∈ P, X < q.val ∧ q.val ≤ 2*X

theorem single (q : Nat.Primes) (hn : n < q.val) :
    ((n.centralBinom.factorization q.val : ℕ) : ℝ) = if q.val ≤ 2*n then 1 else 0 := by
  rw [carry_eq q n (by nlinarith [q.property.two_le]),carry]
  split
  next h => simp [show 2*n/q.val = 1 from Nat.div_eq_of_lt_le (by omega) (by omega)]
  next h => simp [Nat.div_eq_of_lt (lt_of_not_ge h)]

theorem early (hH : H ≠ 0) (hb : Band X P) (x : Nat.Primes → ℝ) (hn : n ≤ X) :
    row H P x n = ∑ q ∈ P, if q.val ≤ 2*n then x q else 0 := by
  rw [row,decode_eq hH]
  refine sum_congr rfl fun q hq => ?_
  rw [single q (hn.trans_lt (hb q hq).1)]
  split <;> ring

theorem full (hH : H ≠ 0) (hb : Band X P) (x : Nat.Primes → ℝ) :
    row H P x X = ∑ q ∈ P, x q := by
  rw [early hH hb x le_rfl]
  exact sum_congr rfl fun q hq => ite_eq_left (hb q hq).2

/-- Odd target 2n+1, with only even factorial rows available. -/
theorem isolate (hH : H ≠ 0) (hb : Band X P) (hx : 2 ≤ X)
    (x : Nat.Primes → ℝ) {p : Nat.Primes} (hp : p ∈ P) (hpn : p.val = 2*n+1) :
    row H P x (n+1) - row H P x n = x p := by
  have hn : n+1 ≤ X := by have := (hb p hp).2; omega
  rw [early hH hb x hn, early hH hb x (by omega : n ≤ X), ← sum_sub_distrib]
  rw [sum_eq_single_of_mem p hp]
  · rw [ite_eq_left (by omega : p.val ≤ 2*(n+1)), ite_eq_right (by omega : ¬p.val ≤ 2*n), sub_zero]
  · intro q hq hne
    have hval : q.val ≠ p.val := fun h => hne (Subtype.ext h)
    have hlo := (hb q hq).1
    obtain ⟨k,hk⟩ := q.property.odd_of_ne_two (by omega)
    split_ifs <;> first | exact sub_self _ | omega

theorem robust (hH : H ≠ 0) (hb : Band X P) (hx : 2 ≤ X)
    (x : Nat.Primes → ℝ) {p : Nat.Primes} (hp : p ∈ P) (hpn : p.val = 2*n+1)
    (y : ℕ → ℝ) (e : ℝ) (hy : ∀ j ≤ X, |y j - row H P x j| ≤ e) :
    |y (n+1) - y n - x p| ≤ 2*e := by
  have hn : n+1 ≤ X := by have := (hb p hp).2; omega
  rw [← isolate hH hb hx x hp hpn, sub_sub_sub_comm, two_mul]
  exact (abs_sub _ _).trans (add_le_add (hy (n+1) hn) (hy n (by omega)))

section Angular
theorem band_of_covers (hc : Covers X P) : Band X P := by
  intro q hq
  obtain ⟨ha,hb,_⟩ := ((covers_iff X P).mp hc q).mp hq
  exact ⟨ha,hb⟩

theorem angular_row (hc : Covers X P) (z : Nat.Primes → Point)
    (hz : ∀ q ∈ P, z q ∈ annulus X ∧ N (z q) = q.val) (B : ℕ) (hn : n ≤ X) :
    signedLog B X n.centralBinom =
      row dottieHeight P (fun q => log q.val * midpoint B (z q)) n := by
  rw [signedLog_eq hc, early dottie_pos.ne' (band_of_covers hc) _ hn]
  refine sum_congr rfl fun q hq => ?_
  simp only [signed_at q.property (hz q hq).1 (hz q hq).2,
      q.property.dvd_iff_one_le_factorization (Nat.centralBinom_pos n).ne']
  have h := single q (hn.trans_lt (band_of_covers hc q hq).1)
  by_cases he : q.val ≤ 2*n
  · rw [ite_eq_left he] at h
    have h1 : n.centralBinom.factorization q.val = 1 := by exact_mod_cast h
    simp [he,h1]
  · rw [ite_eq_right he] at h
    have h0 : n.centralBinom.factorization q.val = 0 := by exact_mod_cast h
    simp [he,h0]

theorem angular_atom (hc : Covers X P) (hx : 2 ≤ X) (z : Nat.Primes → Point)
    (hz : ∀ q ∈ P, z q ∈ annulus X ∧ N (z q) = q.val)
    (B : ℕ) {p : Nat.Primes} (hp : p ∈ P) (hpn : p.val = 2*n+1) :
    signedLog B X (n+1).centralBinom - signedLog B X n.centralBinom =
      log p.val * midpoint B (z p) := by
  have hn : n+1 ≤ X := by have := (band_of_covers hc p hp).2; omega
  rw [angular_row hc z hz B hn,angular_row hc z hz B (by omega : n ≤ X)]
  exact isolate dottie_pos.ne' (band_of_covers hc) hx _ hp hpn

theorem angular_total (hc : Covers X P) (z : Nat.Primes → Point)
    (hz : ∀ q ∈ P, z q ∈ annulus X ∧ N (z q) = q.val) (B : ℕ) :
    |signedLog B X X.centralBinom - ∑ q ∈ P, log q.val * cosine (z q)| ≤
      (X:ℝ) * log 4 / 2^B := by
  rw [angular_row hc z hz B le_rfl, full dottie_pos.ne' (band_of_covers hc), ← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ q ∈ P, log q.val * (1/2^B) := by
      refine sum_le_sum fun q hq => ?_
      have hh : 0 ≤ log q.val := log_nonneg (by exact_mod_cast q.property.one_lt.le)
      rw [← mul_sub,abs_mul,abs_of_nonneg hh]
      exact mul_le_mul_of_nonneg_left (midpoint_error B ((hz q hq).2.symm ▸ q.property.pos)) hh
    _ ≤ _ := by
      rw [← sum_mul, ← mul_div_assoc,mul_one]
      exact div_le_div_of_nonneg_right (total_log hc) (by positivity)

end Angular

section Gaussian
variable (K : Type) [Field K] [NumberField K]
open LiuPrime

/-- Reweight the early row by the known density to obtain the original
mass exactly on this band. -/
theorem exact_mass (hb : Band X P) (δ T : ℝ) (i : ℕ) :
    row dottieHeight P (fun q => coeff K δ T i q * density q) X = mass K δ T i P := by
  rw [full dottie_pos.ne' hb, mass_eq]

/-- Without reweighting, one actual paintRow recovers the band mass within
a one-sided relative error of 1/X. -/
theorem paint_mass (hb : Band X P) (δ T : ℝ) (i : ℕ) (D : ℕ)
    (hD : ∀ p ∈ P, Split K p ↔ p.val ∣ D) :
    let A := paintRow (Module.finrank ℚ K) D δ T i P X / 2
    let M := mass K δ T i P
    M ≤ A ∧ (X:ℝ) * (A-M) ≤ M := by
  have hw : ∀ q ∈ P, 2*X < q.val^2 :=
    fun q hq => by have := (hb q hq).1; nlinarith [q.property.two_le]
  dsimp only
  rw [paint_eq K D δ T i P hD X hw, full dottie_pos.ne' hb, mass_eq,
     sum_div, ← sum_sub_distrib, mul_sum]
  have he (q : Nat.Primes) : coeff K δ T i q / 2 - coeff K δ T i q * density q =
      coeff K δ T i q / (2*q.val) := by
    have hq : (0:ℝ) < q.val := by exact_mod_cast q.property.pos
    rw [density]
    field_simp
    ring
  constructor
  · refine sum_le_sum fun q _ => sub_nonneg.mp ?_
    rw [he]
    exact div_nonneg (coeff_nonneg K δ T i q) (by positivity)
  · refine sum_le_sum fun q hq => ?_
    rw [he, density, ← mul_div_assoc, ← mul_div_assoc]
    apply div_le_div_of_nonneg_right _ (by positivity)
    rw [mul_comm (X:ℝ)]
    apply mul_le_mul_of_nonneg_left _ (coeff_nonneg K δ T i q)
    have hh : (X:ℝ) + 1 ≤ q.val := by exact_mod_cast (hb q hq).1
    linarith

end Gaussian

end FieldTarget.EarlyBand

#print axioms FieldTarget.EarlyBand.robust
#print axioms FieldTarget.EarlyBand.angular_atom
#print axioms FieldTarget.EarlyBand.angular_total
#print axioms FieldTarget.EarlyBand.paint_mass
#print axioms FieldTarget.EarlyBand.exact_mass
