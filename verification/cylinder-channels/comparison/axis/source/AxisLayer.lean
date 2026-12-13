import OrbitAnalyticTurn
import Mathlib.Algebra.Algebra.Hom.Rat

/-!
# The mean over all nonidentity directions fixing an embedded field

One analytic series suffices for the whole layer. Its residue is the
difference of normalized zeta orders divided by the layer size. The
cardinality formula also gives the pole normalization without a
distribution theorem for any single nonidentity direction.

Degree-one prime series use OrbitAnalyticTurn and OpenAI math's
Primes/Zeta.lean and Primes/DirichletAPI.lean, revision
0a7d702ba75db81ba09de7600adeefcd637588c1, Apache-2.0.
-/
namespace FieldTarget.AxisLayer
open Finset IntermediateField
open PrimePairs.RelativeSelector
open OAI.NumberTheory.ExtendedRiemannHypothesis
open OAI.NumberTheory.ExtendedRiemannHypothesis.Primes
open scoped Classical

noncomputable section
variable {K k : Type} [Field K] [NumberField K] [Field k] [NumberField k]
  {f F : ℂ → ℂ}

/-- Nonvanishing on the entire closed half-plane for the pole-removed continuation. -/
theorem right (hf : IsContinuation K f) {z : ℂ} (hz : 1 ≤ z.re) : f z ≠ 0 := by
  by_cases h : z = 1
  · rw [h]
    exact hf.one_ne_zero
  intro he
  apply order_detects hf he
  rcases hz.eq_or_lt with ha | ha
  · have hb := OrbitAnalyticTurn.boundary hf z ha.symm
    rw [ite_eq_right h] at hb
    exact neg_eq_zero.mp hb
  · obtain ⟨_,_,hs⟩ := zeta_hasResidues hf
    rw [orderPerDegree,neg_eq_zero.mp (hs z ha).1,zero_div]

variable [IsGalois ℚ K]

theorem identity (K : Type) [Field K] [NumberField K] [IsGalois ℚ K] :
    ∃ r, PrimeAnalytic (primeWeight (1 : Gal(K/ℚ))) r (Module.finrank ℚ K) := by
  obtain ⟨_,hf,_⟩ := existsContinuation K
  exact ⟨_,OrbitAnalyticTurn.identity hf⟩

variable (i : k →+* K)

theorem nonempty (hf : IsContinuation K f) (hF : IsContinuation k F)
    {z : ℂ} (hz : 1/2 < z.re) (hdiff : orderPerDegree K f z - orderPerDegree k F z ≠ 0) :
    Nonempty (Layer i) := by
  by_contra h
  have : IsEmpty (Layer i) := not_nonempty_iff.mp h
  let := Fintype.ofFinite (Layer i)
  have zero : HasResidues (fun p => ∑ g : Layer i, (primeWeight g.val p : ℂ)) (fun _ => 0) := by
    apply HasResidues.zero.congr_cofinite
    exact Filter.Eventually.of_forall fun p =>
      (Finset.sum_eq_zero fun (g : Layer i) (_ : g ∈ (@Finset.univ (Layer i) _)) =>
        (h ⟨g⟩).elim).symm
  exact hdiff ((OrbitAnalyticTurn.layer i hf hF).unique zero hz)

variable [Fintype (Layer i)]

def mean (p : Nat.Primes) : ℝ :=
  (∑ g : Layer i, primeWeight g.val p) / Fintype.card (Layer i)

def residue (f F : ℂ → ℂ) (z : ℂ) : ℂ :=
  (orderPerDegree K f z - orderPerDegree k F z) / Fintype.card (Layer i)

theorem degree :
    Module.finrank ℚ k * (Fintype.card (Layer i) + 1) = Module.finrank ℚ K := by
  let L := i.toRatAlgHom.fieldRange
  let e : k ≃ₐ[ℚ] L := AlgEquiv.ofBijective i.toRatAlgHom.rangeRestrict
    ⟨RingHom.injective _,AlgHom.rangeRestrict_surjective _⟩
  have fix (g : Gal(K/ℚ)) : (∀ x, g (i x) = i x) ↔ g ∈ L.fixingSubgroup := by
    rw [IntermediateField.mem_fixingSubgroup_iff]
    exact ⟨fun h _ ⟨x,hx⟩ => hx ▸ h x, fun h x => h _ ⟨x,rfl⟩⟩
  let a : Layer i ≃ {g : L.fixingSubgroup // g ≠ 1} := {
    toFun := fun g => ⟨⟨_,(fix _).mp g.property.1⟩,fun h => g.property.2 (congrArg Subtype.val h)⟩
    invFun := fun g => ⟨_,(fix _).mpr g.val.property,fun h => g.property (Subtype.ext h)⟩
    left_inv := fun _ => rfl
    right_inv := fun _ => rfl }
  let := Fintype.ofFinite L.fixingSubgroup
  have hcard : Fintype.card (Layer i) + 1 = Module.finrank L K := by
    rw [Fintype.card_congr a, Fintype.card_subtype_compl (fun g : L.fixingSubgroup => g = 1),
      Fintype.card_subtype_eq, Nat.sub_add_cancel (Fintype.card_pos_iff.mpr inferInstance),
      ← Nat.card_eq_fintype_card, IsGalois.card_fixingSubgroup_eq_finrank]
  rw [hcard,e.toLinearEquiv.finrank_eq]
  exact Module.finrank_mul_finrank ℚ L K

theorem analytic (hf : IsContinuation K f) (hF : IsContinuation k F)
    (hne : Nonempty (Layer i)) :
    PrimeAnalytic (mean i) (residue i f F) (Module.finrank ℚ K) := by
  have hc : 0 < Fintype.card (Layer i) := Fintype.card_pos_iff.mpr hne
  have hr : (0:ℝ) < Fintype.card (Layer i) := Nat.cast_pos.mpr hc
  have hc' : (Fintype.card (Layer i) : ℂ) ≠ 0 := by exact_mod_cast hc.ne'
  constructor
  · have h := (OrbitAnalyticTurn.layer i hf hF).mul (Fintype.card (Layer i) : ℂ)⁻¹
    have he : (fun z => (Fintype.card (Layer i) : ℂ)⁻¹ *
        (orderPerDegree K f z - orderPerDegree k F z)) = residue i f F := by
      funext z
      rw [residue,div_eq_mul_inv,mul_comm]
    rw [he] at h
    apply h.congr_cofinite
    exact Filter.Eventually.of_forall fun p => by
      dsimp only [mean]
      rw [Complex.ofReal_div,Complex.ofReal_sum,Complex.ofReal_natCast,
        div_eq_mul_inv,mul_comm]
  · intro z hz
    have h₁ := OrbitAnalyticTurn.boundary hf z hz
    have h₂ := OrbitAnalyticTurn.boundary hF z hz
    rw [residue,div_eq_iff hc']
    by_cases he : z = 1
    · rw [ite_eq_left he] at h₁ h₂ ⊢
      have hd : (Module.finrank ℚ k : ℂ) * ((Fintype.card (Layer i) : ℂ) + 1) =
          (Module.finrank ℚ K : ℂ) := by exact_mod_cast degree i
      have hn : (Module.finrank ℚ K : ℂ) ≠ 0 := by exact_mod_cast Module.finrank_pos.ne'
      have hn' : (Module.finrank ℚ k : ℂ) ≠ 0 := by exact_mod_cast Module.finrank_pos.ne'
      have heq : 1 / (Module.finrank ℚ k : ℂ) =
          ((Fintype.card (Layer i) : ℂ) + 1) / (Module.finrank ℚ K : ℂ) := by
        rw [div_eq_div_iff hn' hn,one_mul,mul_comm]
        exact hd.symm
      rw [heq] at h₂
      linear_combination h₂ - h₁
    · rw [ite_eq_right he] at h₁ h₂ ⊢
      linear_combination h₂ - h₁
  · intro p
    exact div_nonneg (sum_nonneg fun _ _ => primeWeight_nonneg _ _) hr.le
  · intro p
    rw [mean,div_le_iff₀ hr]
    refine (sum_le_sum fun g (_ : g ∈ (@univ (Layer i) _)) => primeWeight_le g.val p).trans ?_
    rw [sum_const,card_univ,nsmul_eq_mul,mul_comm]

end
end FieldTarget.AxisLayer

#print axioms FieldTarget.AxisLayer.right
#print axioms FieldTarget.AxisLayer.identity
#print axioms FieldTarget.AxisLayer.nonempty
#print axioms FieldTarget.AxisLayer.degree
#print axioms FieldTarget.AxisLayer.analytic
