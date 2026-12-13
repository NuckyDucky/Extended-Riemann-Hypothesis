import PositiveSelection
import CommutatorField
import OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Digit.Exists

namespace FieldTarget.PrimePairs.RelativeSelector

open Filter NumberField ArtinPrimitiveRootsConjecture
open OAI.NumberTheory.ExtendedRiemannHypothesis
open OAI.NumberTheory.ExtendedRiemannHypothesis.Primes
open scoped Classical
open private frequently_of_smoothed from CommutatorSelect

/-!
# A relative nonidentity selector

An arbitrary embedded subfield determines which elements survive. Before
any zero hypothesis, the sum measures the difference of the two normalized
orders. With RH for the smaller field, the difference is nonnegative and
detects each proposed zero of the larger field.
-/

variable {K k : Type} [Field K] [NumberField K] [IsGalois ℚ K]
  [Field k] [NumberField k] (i : k →+* K)

abbrev Layer := {g : Gal(K/ℚ) // (∀ x, g (i x) = i x) ∧ g ≠ 1}

noncomputable def orderPerDegree (L : Type) [Field L] [NumberField L]
    (f : ℂ → ℂ) (z : ℂ) : ℂ :=
  ((meromorphicOrderAt (meromorphicZeta f) z).untop₀ : ℂ) / (Module.finrank ℚ L : ℂ)

section
variable [Fintype Gal(K/ℚ)] [Fintype (Layer i)]
  {r : Gal(K/ℚ) → ℂ → ℂ}
  (hr : ∀ g, PrimeAnalytic (primeWeight g) (r g) (Module.finrank ℚ K))
  {f F : ℂ → ℂ} (hf : IsContinuation K f) (hF : IsContinuation k F)
  {z : ℂ} (hl : 1 / 2 < z.re)
include hr hf hF hl

/-- This identity does not require a hypothesis on the zeros of either field. -/
theorem layer_difference :
    (∑ g : Layer i, r g.val z) = orderPerDegree K f z - orderPerDegree k F z := by
  let T := Finset.univ.filter (fun g : Gal(K/ℚ) => ∀ x, g (i x) = i x)
  have he : ∑ g ∈ T.erase 1, r g z = ∑ g : Layer i, r g.val z :=
    Finset.sum_subtype (p := fun g => (∀ x, g (i x) = i x) ∧ g ≠ 1)
      (T.erase 1) (by simp [T, and_comm]) (fun g => r g z)
  have hfix := (frobZeta i hr).unique (zeta_hasResidues hF) hl
  change (Module.finrank ℚ k : ℂ) *
    (∑ g, if ∀ x, g (i x) = i x then r g z else 0) = _ at hfix
  rw [← Finset.sum_filter, ← Finset.add_sum_erase T _ (show (1 : Gal(K/ℚ)) ∈ T by simp [T]),
    he] at hfix
  have hid := (frobZeta (RingHom.id K) hr).unique (zeta_hasResidues hf) hl
  change (Module.finrank ℚ K : ℂ) * (∑ g, if ∀ x : K, g x = x then r g z else 0) = _ at hid
  rw [residue_full_field (K := K) (fun g => r g z)] at hid
  have negK : orderPerDegree K f z = -r 1 z := by
    rw [orderPerDegree, div_eq_iff (by exact_mod_cast Module.finrank_pos.ne'),
      neg_mul, mul_comm, hid, neg_neg]
  have negk : orderPerDegree k F z = -(r 1 z + ∑ g : Layer i, r g.val z) := by
    rw [orderPerDegree, div_eq_iff (by exact_mod_cast Module.finrank_pos.ne'),
      neg_mul, mul_comm, hfix, neg_neg]
  rw [negK, negk]
  ring

end

theorem base_order_zero {F : ℂ → ℂ} (hF : IsContinuation k F) (h : DedekindZetaRH k)
    {z : ℂ} (hl : 1/2 < z.re) (hu : z.re < 1) : orderPerDegree k F z = 0 := by
  have hzeta : IsDedekindZeta k (meromorphicZeta F) :=
    ⟨fun _ hs => (hF.analyticAt hs).differentiableAt.differentiableWithinAt,
      fun _ hs => hF.meromorphicZeta_eq hs⟩
  have hn : meromorphicZeta F z ≠ 0 := fun he =>
    hl.ne' (h _ hzeta z (by linarith only [hl]) hu he)
  simp [orderPerDegree, WithTop.untop₀_eq_zero, hF.order_ne_top,
    (hF.meromorphicNFAt z).meromorphicOrderAt_eq_zero_iff, hn]

omit [IsGalois ℚ K] in
theorem order_nonneg {f : ℂ → ℂ} (hf : IsContinuation K f)
    {z : ℂ} (hu : z.re < 1) : 0 ≤ (orderPerDegree K f z).re := by
  have h1 : z ≠ 1 := by rintro rfl; simp at hu
  have ho := WithTop.untop₀_nonneg.mpr (hf.analyticAt h1).meromorphicOrderAt_nonneg
  rw [orderPerDegree, ← Complex.ofReal_intCast, ← Complex.ofReal_natCast,
    ← Complex.ofReal_div, Complex.ofReal_re]
  exact div_nonneg (by exact_mod_cast ho) (by positivity)

omit [IsGalois ℚ K] in
theorem order_detects {f : ℂ → ℂ} (hf : IsContinuation K f) {z : ℂ} (hz : f z = 0) :
    orderPerDegree K f z ≠ 0 := by
  have hd : Module.finrank ℚ K ≠ 0 := Module.finrank_pos.ne'
  simp [orderPerDegree, hd, WithTop.untop₀_eq_zero, hf.order_ne_top,
    (hf.meromorphicNFAt z).meromorphicOrderAt_eq_zero_iff, meromorphicZeta, hz]

end FieldTarget.PrimePairs.RelativeSelector

#print axioms FieldTarget.PrimePairs.RelativeSelector.layer_difference
#print axioms FieldTarget.PrimePairs.RelativeSelector.base_order_zero
#print axioms FieldTarget.PrimePairs.RelativeSelector.order_nonneg
#print axioms FieldTarget.PrimePairs.RelativeSelector.order_detects
