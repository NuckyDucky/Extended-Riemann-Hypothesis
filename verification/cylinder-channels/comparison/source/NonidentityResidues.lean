import CommutatorSelect

namespace FieldTarget.PrimePairs.NonidentityResidues
open OAI.NumberTheory.ExtendedRiemannHypothesis
open OAI.NumberTheory.ExtendedRiemannHypothesis.Primes
open private residue_sum_zero_iff from CommutatorSelect
open scoped Classical

abbrev S (K : Type) [Field K] [NumberField K] :=
  {g : Gal(K/ℚ) // g ∈ commutator Gal(K/ℚ) ∧ g ≠ 1}

variable {K : Type} [Field K] [NumberField K] [IsGalois ℚ K]
  [Fintype Gal(K/ℚ)] [Fintype (S K)]
  {r : Gal(K/ℚ) → ℂ → ℂ}
  (hr : ∀ g, PrimeAnalytic (primeWeight g) (r g) (Module.finrank ℚ K))
  {f : ℂ → ℂ} (hf : IsContinuation K f)
  {z : ℂ} (hl : 1 / 2 < z.re) (hu : z.re < 1)
include hr hf hl hu

/-- In the open right half-strip the abelian base contributes zero, so removing
the identity leaves the normalized vanishing order of the full field. -/
theorem sum_eq_order :
    (∑ g : S K, r g.val z) =
      ((meromorphicOrderAt (meromorphicZeta f) z).untop₀ : ℂ) / (Module.finrank ℚ K : ℂ) := by
  let H := commutator Gal(K/ℚ)
  let : Fintype H := Fintype.ofFinite H
  obtain ⟨G, hG, -⟩ := existsContinuation (base K)
  have hbase : ArtinPrimitiveRootsConjecture.IsDedekindZeta (base K) (meromorphicZeta G) :=
    ⟨fun _ hs => (hG.analyticAt hs).differentiableAt.differentiableWithinAt,
      fun _ hs => hG.meromorphicZeta_eq hs⟩
  have hn : meromorphicZeta G z ≠ 0 := fun h =>
    hl.ne' (alpoge_base_rh K _ hbase z (by linarith) hu h)
  have hfix := (residue_sum_zero_iff hr (base K).val.toRingHom hG hl).mpr hn
  have hsum : ∑ g : H, r g.val z = 0 :=
    (residue_abelian_base (K := K) (fun g => r g z)).symm.trans hfix
  let T := Finset.univ.filter (fun g : Gal(K/ℚ) => g ∈ H)
  have hT : (∑ g ∈ T, r g z) = 0 :=
    (Finset.sum_subtype (p := fun g => g ∈ H) T (by simp [T]) (fun g => r g z)).trans hsum
  have hs : (∑ g ∈ T.erase 1, r g z) = ∑ g : S K, r g.val z :=
    Finset.sum_subtype (p := fun g => g ∈ H ∧ g ≠ 1) (T.erase 1) (by simp [T, and_comm]) (fun g => r g z)
  rw [← Finset.add_sum_erase T _ (show (1 : Gal(K/ℚ)) ∈ T by simp [T]), hs] at hT
  have hid := (frobZeta (RingHom.id K) hr).unique (zeta_hasResidues hf) hl
  change (Module.finrank ℚ K : ℂ) * (∑ g, if ∀ x : K, g x = x then r g z else 0) = _ at hid
  rw [residue_full_field (K := K) (fun g => r g z)] at hid
  have hd : (Module.finrank ℚ K : ℂ) ≠ 0 := by exact_mod_cast Module.finrank_pos.ne'
  apply (eq_div_iff hd).mpr
  rw [eq_neg_of_add_eq_zero_right hT, neg_mul, mul_comm, hid, neg_neg]

theorem sum_re_nonneg : 0 ≤ (∑ g : S K, r g.val z).re := by
  rw [sum_eq_order hr hf hl hu]
  have h1 : z ≠ 1 := by rintro rfl; simp at hu
  have ho := WithTop.untop₀_nonneg.mpr (hf.analyticAt h1).meromorphicOrderAt_nonneg
  rw [← Complex.ofReal_intCast, ← Complex.ofReal_natCast, ← Complex.ofReal_div, Complex.ofReal_re]
  exact div_nonneg (by exact_mod_cast ho) (by positivity)

theorem sum_ne_zero (hz : f z = 0) : (∑ g : S K, r g.val z) ≠ 0 := by
  rw [sum_eq_order hr hf hl hu]
  have hd : Module.finrank ℚ K ≠ 0 := Module.finrank_pos.ne'
  simp [hd, WithTop.untop₀_eq_zero, hf.order_ne_top,
    (hf.meromorphicNFAt z).meromorphicOrderAt_eq_zero_iff, meromorphicZeta, hz]

#print axioms FieldTarget.PrimePairs.NonidentityResidues.sum_eq_order
#print axioms FieldTarget.PrimePairs.NonidentityResidues.sum_re_nonneg
#print axioms FieldTarget.PrimePairs.NonidentityResidues.sum_ne_zero
end FieldTarget.PrimePairs.NonidentityResidues

