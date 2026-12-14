import SuperZeta.Reference
import Mathlib.NumberTheory.LSeries.DirichletContinuation
import Mathlib.NumberTheory.LegendreSymbol.ZModChar

/-! Voros (2003), §5, equations (59), (86)–(89).
The reference eigenvalues are those in the existing SuperZeta.Reference,
not a newly postulated spectrum. -/
noncomputable section
namespace SuperZeta.Voros
open Complex SuperZeta.Reference

def chi4 : DirichletCharacter ℂ 4 := ZMod.χ₄.ringHomComp (Int.castRingHom ℂ)
def beta (w : ℂ) : ℂ := chi4.LFunction w

def oddTerm (w : ℂ) (n : ℕ) : ℂ := 1 / ((2*n+1 : ℕ) : ℂ)^w
def positive (w : ℂ) : ℂ := ∑' n : ℕ, oddTerm w (2*n)
def negative (w : ℂ) : ℂ := ∑' n : ℕ, oddTerm w (2*n+1)

theorem split_sum {a : ℕ → ℂ} (ha : Summable a) :
    ∑' n, a n = (∑' n, a (2*n)) + ∑' n, a (2*n+1) :=
  (tsum_even_add_odd (f := a)
    (ha.comp_injective (i := fun n => 2*n) (by intro i j h; dsimp at h; omega))
    (ha.comp_injective (i := fun n => 2*n+1) (by intro i j h; dsimp at h; omega))).symm

theorem odd_summable {w : ℂ} (hw : 1 < w.re) : Summable (oddTerm w) :=
  (SuperZeta.Reference.odd_hasSum hw).summable

theorem normalized_total {w : ℂ} (hw : 1 < w.re) :
    positive w + negative w = (1 - 1 / (2:ℂ)^w) * riemannZeta w := by
  calc
    positive w + negative w = ∑' n, oddTerm w n := (split_sum (odd_summable hw)).symm
    _ = _ := (SuperZeta.Reference.odd_hasSum hw).tsum_eq

theorem normalized_beta {w : ℂ} (hw : 1 < w.re) :
    positive w - negative w = beta w := by
  let a : ℕ → ℂ := LSeries.term (fun n : ℕ => chi4 n) w
  have ha : Summable a := chi4.LSeriesSummable_of_one_lt_re hw
  have hb : Summable (fun n : ℕ => a (2*n+1)) :=
    ha.comp_injective (i := fun n : ℕ => 2*n+1) (by intro i j h; dsimp at h; omega)
  have he (n : ℕ) : a (2*n) = 0 := by
    by_cases h : 2*n = 0
    · simp [h, a]
    · dsimp [a]
      rw [LSeries.term_of_ne_zero h]
      change ((ZMod.χ₄ ((2*n : ℕ) : ZMod 4) : ℤ) : ℂ) /
        ((2*n : ℕ) : ℂ)^w = 0
      rw [ZMod.χ₄_nat_eq_if_mod_four]
      simp [show (2*n)%2 = 0 by omega]
  have hp (n : ℕ) : a (2*(2*n)+1) = oddTerm w (2*n) := by
    dsimp [a, oddTerm]
    rw [LSeries.term_of_ne_zero (by omega)]
    change ((ZMod.χ₄ ((2*(2*n)+1 : ℕ) : ZMod 4) : ℤ) : ℂ) /
      ((2*(2*n)+1 : ℕ) : ℂ)^w = _
    rw [ZMod.χ₄_nat_one_mod_four (by omega)]
    norm_num
  have hm (n : ℕ) : a (2*(2*n+1)+1) = -oddTerm w (2*n+1) := by
    dsimp [a, oddTerm]
    rw [LSeries.term_of_ne_zero (by omega)]
    change ((ZMod.χ₄ ((2*(2*n+1)+1 : ℕ) : ZMod 4) : ℤ) : ℂ) /
      ((2*(2*n+1)+1 : ℕ) : ℂ)^w = _
    rw [ZMod.χ₄_nat_three_mod_four (by omega)]
    simp [neg_div]
  symm
  calc
    beta w = ∑' n, a n := chi4.LFunction_eq_LSeries hw
    _ = (∑' n, a (2*n)) + ∑' n, a (2*n+1) := split_sum ha
    _ = ∑' n, a (2*n+1) := by simp only [he, tsum_zero, zero_add]
    _ = (∑' n, a (2*(2*n)+1)) + ∑' n, a (2*(2*n+1)+1) := split_sum hb
    _ = positive w - negative w := by
      simp only [hp, hm, tsum_neg, positive, negative, sub_eq_add_neg]

/- The mode scaling below is the proof of the private mode lemma in the
   repository's Reference.lean, exposed locally without changing that source. -/
private theorem referenceMode (s : ℂ) (n : ℕ) :
    (eigenvalue n : ℂ)^(-s) =
      (Real.pi : ℂ)^(-(2*s)) * (2:ℂ)^(2*s) * (1 / ((2*n+1 : ℕ) : ℂ)^(2*s)) := by
  have ho : (0:ℝ) < (2*n+1 : ℕ) := by positivity
  have he : 0 < eigenvalue n := by unfold eigenvalue; positivity
  have log_e : Real.log (eigenvalue n) =
      2 * (Real.log Real.pi + Real.log (2*n+1 : ℕ) - Real.log 2) := by
    have ar : (n:ℝ)+1/2 = (↑(2*n+1 : ℕ):ℝ)/2 := by push_cast; ring
    rw [eigenvalue, Real.log_pow, ar, Real.log_mul Real.pi_ne_zero (by positivity),
      Real.log_div (ne_of_gt ho) (by norm_num)]
    ring
  rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr he.ne'),
    Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero),
    Complex.cpow_def_of_ne_zero (by norm_num : (2:ℂ)≠0),
    Complex.cpow_def_of_ne_zero (by exact_mod_cast (by omega : 2*n+1≠0)),
    ← Complex.ofReal_log he.le, ← Complex.ofReal_log Real.pi_pos.le,
    ← Complex.natCast_log, log_e]
  have htwo : log (2:ℂ) = ↑(Real.log 2) := by norm_cast
  rw [htwo, one_div, ← exp_neg, ← exp_add, ← exp_add]
  push_cast
  ring_nf


def amplitude (s : ℂ) : ℂ := 2 * (Real.pi : ℂ)^(-(2*s)) * (2:ℂ)^(2*s)
def evenReading (s : ℂ) : ℂ :=
  ∑' n : ℕ, 2 * (eigenvalue (2*n) : ℂ)^(-s)
def oddReading (s : ℂ) : ℂ :=
  ∑' n : ℕ, 2 * (eigenvalue (2*n+1) : ℂ)^(-s)

theorem even_reading (s : ℂ) : evenReading s = amplitude s * positive (2*s) := by
  unfold evenReading amplitude positive
  rw [← tsum_mul_left]
  apply tsum_congr
  intro n
  rw [referenceMode]
  unfold oddTerm
  ring

theorem odd_reading (s : ℂ) : oddReading s = amplitude s * negative (2*s) := by
  unfold oddReading amplitude negative
  rw [← tsum_mul_left]
  apply tsum_congr
  intro n
  rw [referenceMode]
  unfold oddTerm
  ring

theorem total_reading {s : ℂ} (hs : 1/2 < s.re) :
    evenReading s + oddReading s = Spectrum.riemannFactor s * riemannZeta (2*s) := by
  have h := SuperZeta.Reference.reference_hasSum hs
  exact (split_sum h.summable).symm.trans h.tsum_eq

theorem signed_reading {s : ℂ} (hs : 1/2 < s.re) :
    evenReading s - oddReading s = amplitude s * beta (2*s) := by
  have hw : 1 < (2*s).re := by simp [two_mul]; linarith
  rw [even_reading, odd_reading, ← mul_sub, normalized_beta hw]

theorem gaussian_product {s : ℂ} (hs : 1/2 < s.re) :
    evenReading s ^ 2 - oddReading s ^ 2 =
      Spectrum.riemannFactor s * amplitude s *
        (riemannZeta (2*s) * beta (2*s)) := by
  calc
    _ = (evenReading s + oddReading s) * (evenReading s - oddReading s) := by ring
    _ = _ := by rw [total_reading hs, signed_reading hs]; ring

end SuperZeta.Voros
#print axioms SuperZeta.Voros.normalized_total
#print axioms SuperZeta.Voros.normalized_beta
#print axioms SuperZeta.Voros.even_reading
#print axioms SuperZeta.Voros.odd_reading
#print axioms SuperZeta.Voros.total_reading
#print axioms SuperZeta.Voros.signed_reading
#print axioms SuperZeta.Voros.gaussian_product
