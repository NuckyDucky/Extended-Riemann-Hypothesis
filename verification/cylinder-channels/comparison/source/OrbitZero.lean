import OrbitWindow
import OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Round.Statement
import Mathlib.NumberTheory.Harmonic.Bounds

/-!
# The endpoint m = b⁰ = 1

For large b the smoothed reading at any single admissible dilation costs
at most log(b^102) times a harmonic sum. The required excess alone is 2b.
The empty dilation band still needs a regular fundamental band.
-/
namespace FieldTarget.OrbitZero
open Real Filter Finset
open OAI.NumberTheory.ExtendedRiemannHypothesis.Primes

private def segment (u v : ℝ) (hu : 0 < u) (hv : u < v) : Band where
  intervals := {(u,v)}
  pos := by simpa
  lt := by simpa
  separated := by simp

private theorem carrier (u v : ℝ) (hu : 0 < u) (hv : u < v) :
    (segment u v hu hv).carrier = Set.Icc u v := by
  ext x
  simp [Band.mem_carrier, segment]

/-- One interval covers every orbit. Its core has a buffer at least two
at either end, even when q = 2. -/
theorem regular {b q : ℕ} (hq : 2 ≤ q) (hb : 8 * (q:ℝ) ≤ b) :
    ∃ L core, RegularL b 1 q L core := by
  have hq2 : 2 ≤ (q:ℝ) := by exact_mod_cast hq
  have hq1 : 1 < (q:ℝ) := by linarith
  have hq0 := zero_lt_one.trans hq1
  let L := segment 8 (8*q) (by norm_num) (by linarith)
  let core := segment 10 (6*q) (by norm_num) (by linarith)
  have hL : L.carrier = Set.Icc 8 (8*(q:ℝ)) := carrier ..
  have hc : core.carrier = Set.Icc 10 (6*(q:ℝ)) := carrier ..
  refine ⟨L,core,?_,?_,⟨?_,?_⟩,?_,?_,?_⟩
  · rw [hL]
    exact Set.Icc_subset_Icc (by
      have hb1 : 1 ≤ (b:ℝ) := by linarith
      exact (one_div_le_one_div_of_le zero_lt_one hb1).trans (by norm_num)) hb
  · simp [L, Band.card, segment]
  · intro x hx
    obtain ⟨n,hl,hr⟩ := exists_mem_Ico_zpow (show 0 < (8:ℝ) / x by positivity) hq1
    refine ⟨n+1,?_⟩
    rw [hL,Set.mem_Icc]
    refine ⟨((div_lt_iff₀' hx).mp hr).le,?_⟩
    rw [zpow_add₀ hq0.ne', zpow_one, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right ((le_div_iff₀' hx).mp hl) hq0.le
  · simp [Band.logLength, L, segment, log_mul (by norm_num : (8:ℝ) ≠ 0) hq0.ne']
  · rw [hL,hc]
    exact Set.Icc_subset_Icc (by norm_num) (by linarith)
  · rw [hL,hc,interior_Icc]
    intro x hx y hy
    norm_num at hy
    obtain ⟨hl,hr⟩ := abs_le.mp hy
    exact ⟨by linarith [hx.1],by linarith [hx.2]⟩
  · have h := log_le_sub_one_of_pos (by norm_num : 0 < (10:ℝ)/6)
    rw [log_div (by norm_num) (by norm_num)] at h
    simp only [Band.logLength, core, segment, sum_singleton, Nat.cast_one, one_pow, div_one,
      log_mul (by norm_num : (6:ℝ) ≠ 0) hq0.ne']
    linarith

private theorem budget {b : ℝ} (hb : 1 < b) (h : 2000 ≤ log b) :
    log (b^102) * (1 + log (b^102)) < 2*b := by
  have hb0 := zero_lt_one.trans hb
  have hlog : 0 < log (b^102) := log_pos (one_lt_pow₀ hb (by decide))
  have price (x : ℝ) (hx : 0 < x) : log x ≤ 408 + x/408 := by
    have h₁ := log_le_self (show 0 ≤ x/408 by positivity)
    rw [log_div hx.ne' (by norm_num)] at h₁
    linarith only [h₁, log_le_self (by norm_num : (0:ℝ) ≤ 408)]
  refine lt_trans ?_ (show b < 2*b by linarith)
  rw [← log_lt_log_iff (by positivity) hb0, log_mul hlog.ne' (by positivity)]
  have he : log (b^102) = 102 * log b := by rw [log_pow]; norm_num
  linarith only [price _ hlog, price (1 + log (b^102)) (by positivity),he,h]

private theorem prime_sum {U : ℝ} (hu : 1 ≤ U) (P : Finset Nat.Primes)
    (hP : ∀ p ∈ P, (p.val:ℝ) ≤ U) :
    ∑ p ∈ P, log p.val / p.val ≤ log U * (1 + log U) := by
  have hsub : P.image Subtype.val ⊆ Icc 1 ⌊U⌋₊ := by
    intro p hp
    obtain ⟨r,hr,rfl⟩ := mem_image.mp hp
    exact mem_Icc.mpr ⟨r.property.pos,Nat.le_floor (hP r hr)⟩
  have hinv : ∑ p ∈ P, (p.val:ℝ)⁻¹ ≤ 1 + log U := by
    have h := harmonic_floor_le_one_add_log U hu
    rw [harmonic_eq_sum_Icc, Rat.cast_sum] at h
    simp only [Rat.cast_inv, Rat.cast_natCast] at h
    refine le_trans ?_ h
    have h' := sum_le_sum_of_subset_of_nonneg (f := fun p : ℕ => (p:ℝ)⁻¹)
      hsub (fun _ _ _ => by positivity)
    exact (sum_image (s := P) (g := Subtype.val) (f := fun p : ℕ => (p:ℝ)⁻¹)
      Nat.Primes.coe_nat_injective.injOn).symm.trans_le h'
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hinv (log_nonneg hu))
  rw [Finset.mul_sum]
  refine sum_le_sum fun p hp => ?_
  rw [div_eq_mul_inv]
  exact mul_le_mul_of_nonneg_right
    (log_le_log (by exact_mod_cast p.property.pos) (hP p hp)) (by positivity)

/-- The rounding implication at J = 0, including the empty H case. -/
theorem rounded {q : ℕ} (hq : 2 ≤ q) :
    ∀ᶠ b : ℕ in atTop, ∀ (H : Band) (d : ℕ) (w : Nat.Primes → ℝ),
      H.carrier ⊆ Set.Icc (1 / (b : ℝ)) b →
      (∀ p, 0 ≤ w p) → (∀ p, w p ≤ log p.val / p.val) →
      Smoothed b 1 q H d w →
      ∃ L core, RegularL b 1 q L core ∧ BandExcess b 1 q H core d w := by
  have hcast : Tendsto (fun n : ℕ => (n:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  filter_upwards [hcast.eventually (eventually_ge_atTop (8*(q:ℝ))),
    hcast.eventually (eventually_gt_atTop 1),
    (tendsto_log_atTop.comp hcast).eventually (eventually_ge_atTop 2000)] with b hsize hb hlog
  intro H d w hH hw hw' hsm
  obtain ⟨L,core,hreg⟩ := regular hq hsize
  refine ⟨L,core,hreg,fun s hs => False.elim ?_⟩
  obtain ⟨W,_,_,hprob,hread⟩ := hsm
  have hW (z : ℝ) : W z ≤ 1 := by simpa using hprob z {0}
  have hb0 : 0 < (b:ℝ) := zero_lt_one.trans hb
  have hs0 := H.pos_of_mem hs
  have ht : |log s| ≤ log b := by
    have h₁ := log_le_log (by positivity) (hH hs).1
    rw [one_div, log_inv] at h₁
    exact abs_le.mpr ⟨h₁, log_le_log hs0 (hH hs).2⟩
  have hX : 0 < Xval b 1 := by simp only [Xval]; positivity
  let U := Xval b 1 * (b:ℝ)^2
  have hu : U = (b:ℝ)^102 := by simp [U,Xval,← pow_add]
  have hu1 : 1 ≤ U := hu.symm ▸ one_le_pow₀ hb.le
  obtain ⟨P,_,_,mem⟩ := OrbitWindow.interval (show 0 < Xval b 1/(b:ℝ)^2 by positivity)
    (zero_lt_one.trans_le hu1)
  have h := hread s hs
  rw [tsum_eq_sum (s := P)] at h
  · have hsum := prime_sum hu1 P (fun p hp => ((mem p).mp hp).2)
    have hq0 := log_nonneg (show 1 ≤ (q:ℝ) by exact_mod_cast (by omega : 1 ≤ q))
    have hlow := div_nonneg hq0 (Nat.cast_nonneg (α := ℝ) d)
    refine (budget hb hlog).not_ge ?_
    rw [← hu]
    refine le_trans ?_ hsum
    refine le_trans ?_ (le_trans h (sum_le_sum fun p _ => ?_))
    · simp only [Nat.cast_one, div_one]
      exact le_add_of_nonneg_left hlow
    · refine le_trans ?_ (hw' p)
      apply mul_le_of_le_one_right (hw p)
      split
      · exact hW _
      · exact zero_le_one
  · intro p hp
    rw [ite_eq_right,mul_zero]
    exact fun hsup => hp ((mem p).mpr
      (OrbitWindow.support (by exact_mod_cast p.property.pos) hX hb ht hsup).2)

end FieldTarget.OrbitZero

#print axioms FieldTarget.OrbitZero.regular
#print axioms FieldTarget.OrbitZero.rounded
