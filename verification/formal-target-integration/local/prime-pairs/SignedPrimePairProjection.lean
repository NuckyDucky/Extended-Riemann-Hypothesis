import CommutatorSplitPushforward
import SignedPrimePairERH

/-! What the abelian base can see. The uniform group sum is distinguished
from a sum with actual prime weights. No equidistribution is presumed. -/
namespace FieldTarget.PrimePairs
open Finset
open scoped Classical
noncomputable section

variable {G H : Type} [Group G] [Group H]

theorem quotient_weighted_sum [Fintype G] [Fintype H]
    (f : G →* H) (hf : Function.Surjective f) (u : H → ℝ) :
    ∑ g : G, (commutatorSplitCoefficient G g : ℝ) * u (f g) =
      (Nat.card f.ker : ℝ) * ∑ h : H, (commutatorSplitCoefficient H h : ℝ) * u h := by
  have hm : ∀ g ∈ (univ : Finset G), f g ∈ (univ : Finset H) := fun _ _ => mem_univ _
  rw [← sum_fiberwise_of_maps_to hm, mul_sum]
  refine sum_congr rfl fun h _ => ?_
  have hq := congrArg (fun x : ℚ => (x:ℝ)) (sum_commutatorSplitCoefficient_fiber f hf h)
  push_cast at hq
  calc
    _ = ∑ g ∈ univ.filter (fun g : G => f g = h),
        (commutatorSplitCoefficient G g : ℝ) * u h := by
          refine sum_congr rfl fun g hg => ?_
          rw [(mem_filter.mp hg).2]
    _ = _ := by rw [← sum_mul,hq,mul_assoc]

theorem abelian_coefficient_zero [Finite H] [IsMulCommutative H] (h : H) :
    commutatorSplitCoefficient H h = 0 := by
  unfold commutatorSplitCoefficient
  rw [(commutator_eq_bot_iff H).mpr inferInstance, Subgroup.index_bot]
  simp

theorem abelian_test_zero [Fintype G] [Fintype H] [IsMulCommutative H]
    (f : G →* H) (hf : Function.Surjective f) (u : H → ℝ) :
    ∑ g : G, (commutatorSplitCoefficient G g : ℝ) * u (f g) = 0 := by
  rw [quotient_weighted_sum f hf]
  simp [abelian_coefficient_zero]

theorem abelian_prediction_residual [Fintype G] [Fintype H] [IsMulCommutative H]
    (f : G →* H) (hf : Function.Surjective f) (A : G → ℝ) (u : H → ℝ) :
    ∑ g : G, (commutatorSplitCoefficient G g : ℝ) * (A g - u (f g)) =
      ∑ g : G, (commutatorSplitCoefficient G g : ℝ) * A g := by
  simp only [mul_sub,sum_sub_distrib,abelian_test_zero f hf u,sub_zero]

theorem nonabelian_not_pullback [Finite G] (hn : ¬ IsMulCommutative G) :
    ¬ ∃ u : Abelianization G → ℝ, ∀ g : G, (commutatorSplitCoefficient G g : ℝ) =
      u (Abelianization.of g) := by
  rintro ⟨u,hu⟩
  have hne : commutator G ≠ ⊥ := mt (commutator_eq_bot_iff G).mp hn
  obtain ⟨g,hg⟩ := Subgroup.ne_bot_iff_exists_ne_one.mp hne
  have hx : (g:G) ≠ 1 := fun h => hg (Subtype.ext h)
  have hf : Abelianization.of (g:G) = 1 := by
    rw [← MonoidHom.mem_ker, Abelianization.ker_of]
    exact g.property
  have he := hu g
  rw [hf, ← map_one (Abelianization.of : G →* Abelianization G), ← hu 1] at he
  simp [commutatorSplitCoefficient,hx,g.property] at he
  have hc : 0 < (Nat.card G:ℝ) := Nat.cast_pos.mpr Nat.card_pos
  linarith only [he,hc]

theorem base_degree (L : Type) [Field L] [NumberField L] [IsGalois ℚ L] :
    Module.finrank ℚ (base L) = (commutator (L ≃ₐ[ℚ] L)).index := by
  let D := commutator (L ≃ₐ[ℚ] L)
  have hs : Module.finrank (base L) L = Nat.card D := IntermediateField.finrank_fixedField_eq_card D
  apply Nat.eq_of_mul_eq_mul_right (Nat.card_pos (α := D))
  calc
    _ = Module.finrank ℚ (base L) * Module.finrank (base L) L := by rw [hs]
    _ = Module.finrank ℚ L := Module.finrank_mul_finrank ℚ (base L) L
    _ = Nat.card (L ≃ₐ[ℚ] L) := (IsGalois.card_aut_eq_finrank ℚ L).symm
    _ = _ := (Subgroup.index_mul_card D).symm

theorem degree_mark_of_split_labels (L : Type) [Field L] [NumberField L] [IsGalois ℚ L]
    (p : ℕ) (g : L ≃ₐ[ℚ] L)
    (hb : rationalPrimeSplitsCompletely (base L) p ↔ g ∈ commutator (L ≃ₐ[ℚ] L))
    (hl : rationalPrimeSplitsCompletely L p ↔ g = 1) :
    weight (base L) L p = (commutatorSplitCoefficient (L ≃ₐ[ℚ] L) g : ℝ) * Real.log p := by
  unfold weight degreeMark commutatorSplitCoefficient
  rw [base_degree, IsGalois.card_aut_eq_finrank ℚ L]
  simp only [hb,hl,Rat.cast_sub,apply_ite (Rat.cast : ℚ → ℝ),Rat.cast_natCast,Rat.cast_zero]

/-- Actual logarithmic prime masses do not have to be uniformly distributed.
The two splitting rules are explicit hypotheses on the supplied labels. -/
theorem weighted_split_residual (L : Type) [Field L] [NumberField L] [IsGalois ℚ L]
    [Fintype (L ≃ₐ[ℚ] L)] [Fintype H] [IsMulCommutative H]
    (f : (L ≃ₐ[ℚ] L) →* H) (hf : Function.Surjective f) (u : H → ℝ)
    (s : Finset ℕ) (c : ℕ → ℝ) (label : ℕ → (L ≃ₐ[ℚ] L))
    (hb : ∀ p ∈ s, rationalPrimeSplitsCompletely (base L) p ↔
      label p ∈ commutator (L ≃ₐ[ℚ] L))
    (hl : ∀ p ∈ s, rationalPrimeSplitsCompletely L p ↔ label p = 1) :
    ∑ p ∈ s, c p * weight (base L) L p =
      ∑ g : L ≃ₐ[ℚ] L, (commutatorSplitCoefficient (L ≃ₐ[ℚ] L) g : ℝ) *
        ((∑ p ∈ s.filter (fun p => label p = g), c p * Real.log p) - u (f g)) := by
  let A := fun g : L ≃ₐ[ℚ] L => ∑ p ∈ s.filter (fun p => label p = g), c p * Real.log p
  have hm : ∀ p ∈ s, label p ∈ (univ : Finset (L ≃ₐ[ℚ] L)) := fun _ _ => mem_univ _
  rw [abelian_prediction_residual f hf A u, ← sum_fiberwise_of_maps_to hm]
  refine sum_congr rfl fun g _ => ?_
  unfold A
  rw [mul_sum]
  refine sum_congr rfl fun p hp => ?_
  obtain ⟨hs,he⟩ := mem_filter.mp hp
  rw [degree_mark_of_split_labels L p (label p) (hb p hs) (hl p hs),he]
  ring

theorem base_test_cannot_represent (L : Type) [Field L] [NumberField L] [IsGalois ℚ L]
    (hn : ¬ IsAbelianGalois ℚ L) :
    ¬ ∃ u : Abelianization (L ≃ₐ[ℚ] L) → ℝ, ∀ g : L ≃ₐ[ℚ] L,
      (commutatorSplitCoefficient (L ≃ₐ[ℚ] L) g : ℝ) = u (Abelianization.of g) := by
  apply nonabelian_not_pullback
  intro h
  let : IsMulCommutative (L ≃ₐ[ℚ] L) := h
  exact hn (IsAbelianGalois.mk)

/-- Two group elements with the same abelian image and opposite signs.
This concerns elements of the finite group, not a claim about prime counts. -/
theorem opposite_signs_same_abelian_image [Finite G] (hn : ¬ IsMulCommutative G) :
    ∃ g : G, Abelianization.of g = Abelianization.of (1:G) ∧
      commutatorSplitCoefficient G 1 < 0 ∧ 0 < commutatorSplitCoefficient G g := by
  have hne : commutator G ≠ ⊥ := mt (commutator_eq_bot_iff G).mp hn
  obtain ⟨g,hg⟩ := Subgroup.ne_bot_iff_exists_ne_one.mp hne
  have hx : (g:G) ≠ 1 := fun h => hg (Subtype.ext h)
  have hc : 1 < Nat.card (commutator G) := by
    let := Fintype.ofFinite (commutator G)
    rw [Nat.card_eq_fintype_card]
    exact Fintype.one_lt_card_iff_nontrivial.mpr ⟨⟨g,1,hg⟩⟩
  have hp : 0 < (commutator G).index := by
    by_contra! h
    have he := Subgroup.index_mul_card (commutator G)
    rw [Nat.eq_zero_of_le_zero h, zero_mul] at he
    exact (Nat.card_pos (α := G)).ne he
  have hi : (commutator G).index < Nat.card G := by
    calc
      _ = (commutator G).index * 1 := (Nat.mul_one _).symm
      _ < (commutator G).index * Nat.card (commutator G) := Nat.mul_lt_mul_of_pos_left hc hp
      _ = _ := Subgroup.index_mul_card _
  refine ⟨g,?_,?_,?_⟩
  · rw [map_one,← MonoidHom.mem_ker,Abelianization.ker_of]
    exact g.property
  · simp only [commutatorSplitCoefficient,Subgroup.one_mem,ite_true,sub_neg]
    exact_mod_cast hi
  · simp only [commutatorSplitCoefficient, g.property, hx, ite_true, ite_false, sub_zero]
    exact_mod_cast hp

theorem quotient_residual_formula [Fintype G] [Fintype H]
    (f : G →* H) (hf : Function.Surjective f) (A : G → ℝ) (u : H → ℝ) :
    (∑ g : G, (commutatorSplitCoefficient G g : ℝ) * A g) =
      (∑ g : G, (commutatorSplitCoefficient H (f g) : ℝ) * A g) +
      ∑ g : G, ((commutatorSplitCoefficient G g : ℝ) -
        (commutatorSplitCoefficient H (f g) : ℝ)) * (A g - u (f g)) := by
  let d := fun g : G => (commutatorSplitCoefficient G g : ℝ) -
    (commutatorSplitCoefficient H (f g) : ℝ)
  have hz : ∑ g : G, d g * u (f g) = 0 := by
    have hm : ∀ g ∈ (univ : Finset G), f g ∈ (univ : Finset H) := fun _ _ => mem_univ _
    rw [← sum_fiberwise_of_maps_to hm]
    refine sum_eq_zero fun h _ => ?_
    have hq := congrArg (fun x : ℚ => (x:ℝ))
      (sum_commutatorSplitCoefficient_fiber_correction_eq_zero f hf h)
    push_cast at hq
    change ∑ g ∈ univ.filter (fun g : G => f g = h), d g = 0 at hq
    calc
      _ = ∑ g ∈ univ.filter (fun g : G => f g = h), d g * u h := by
        refine sum_congr rfl fun g hg => ?_
        rw [(mem_filter.mp hg).2]
      _ = 0 := by rw [← sum_mul,hq,zero_mul]
  rw [← sum_add_distrib]
  apply sub_eq_zero.mp
  rw [← sum_sub_distrib,← hz]
  refine sum_congr rfl fun g _ => ?_
  dsimp [d]
  ring

open ArtinPrimitiveRootsConjecture

/-- Every required overfield has a nonabelian quotient supplied by the
actual embedding of the discriminant -23 field. -/
theorem sextic_restriction (L : Type) [Field L] [NumberField L] [IsGalois ℚ L]
    (i : Discriminant23GaloisField →ₐ[ℚ] L) :
    ∃ f : (L ≃ₐ[ℚ] L) →* (Discriminant23GaloisField ≃ₐ[ℚ] Discriminant23GaloisField),
      Function.Surjective f ∧ ∀ g x, i ((f g) x) = g (i x) := by
  let : Algebra Discriminant23GaloisField L := i.toAlgebra
  let : IsScalarTower ℚ Discriminant23GaloisField L :=
    IsScalarTower.of_algebraMap_eq fun q => (i.commutes q).symm
  refine ⟨AlgEquiv.restrictNormalHom Discriminant23GaloisField,
    AlgEquiv.restrictNormalHom_surjective L, ?_⟩
  intro g x
  exact AlgEquiv.restrictNormal_commutes g Discriminant23GaloisField x

/-- A reusable splitting-label interface for arbitrary weighted prime tests.
No estimate on the difference of the two prime distributions is built in. -/
theorem transfer_weighted_primes (K L : Type) [Field K] [NumberField K] [IsGalois ℚ K]
    [Field L] [NumberField L] [IsGalois ℚ L] [Fintype (L ≃ₐ[ℚ] L)] [Fintype (K ≃ₐ[ℚ] K)]
    (f : (L ≃ₐ[ℚ] L) →* (K ≃ₐ[ℚ] K)) (hf : Function.Surjective f)
    (u : (K ≃ₐ[ℚ] K) → ℝ) (s : Finset ℕ) (c : ℕ → ℝ) (label : ℕ → (L ≃ₐ[ℚ] L))
    (hb : ∀ p ∈ s, rationalPrimeSplitsCompletely (base L) p ↔
      label p ∈ commutator (L ≃ₐ[ℚ] L))
    (hl : ∀ p ∈ s, rationalPrimeSplitsCompletely L p ↔ label p = 1)
    (ha : ∀ p ∈ s, rationalPrimeSplitsCompletely (base K) p ↔
      f (label p) ∈ commutator (K ≃ₐ[ℚ] K))
    (hk : ∀ p ∈ s, rationalPrimeSplitsCompletely K p ↔ f (label p) = 1) :
    (∑ p ∈ s, c p * weight (base L) L p) =
      (∑ p ∈ s, c p * weight (base K) K p) +
      ∑ g : L ≃ₐ[ℚ] L, ((commutatorSplitCoefficient (L ≃ₐ[ℚ] L) g : ℝ) -
        (commutatorSplitCoefficient (K ≃ₐ[ℚ] K) (f g) : ℝ)) *
        ((∑ p ∈ s.filter (fun p => label p = g), c p * Real.log p) - u (f g)) := by
  let A := fun g : L ≃ₐ[ℚ] L => ∑ p ∈ s.filter (fun p => label p = g), c p * Real.log p
  have hm : ∀ p ∈ s, label p ∈ (univ : Finset (L ≃ₐ[ℚ] L)) := fun _ _ => mem_univ _
  have readback (C : (L ≃ₐ[ℚ] L) → ℝ) (w : ℕ → ℝ)
      (he : ∀ p ∈ s, w p = C (label p) * Real.log p) :
      (∑ p ∈ s, c p * w p) = ∑ g : L ≃ₐ[ℚ] L, C g * A g := by
    rw [← sum_fiberwise_of_maps_to hm]
    refine sum_congr rfl fun g _ => ?_
    unfold A
    rw [mul_sum]
    refine sum_congr rfl fun p hp => ?_
    obtain ⟨hs,heq⟩ := mem_filter.mp hp
    rw [he p hs,heq]
    ring
  rw [readback (fun g => (commutatorSplitCoefficient (L ≃ₐ[ℚ] L) g : ℝ)) (weight (base L) L)
        (fun p hp => degree_mark_of_split_labels L p (label p) (hb p hp) (hl p hp)),
      readback (fun g => (commutatorSplitCoefficient (K ≃ₐ[ℚ] K) (f g) : ℝ)) (weight (base K) K)
        (fun p hp => degree_mark_of_split_labels K p (f (label p)) (ha p hp) (hk p hp))]
  exact quotient_residual_formula f hf A u

end
end FieldTarget.PrimePairs

#print axioms FieldTarget.PrimePairs.quotient_weighted_sum
#print axioms FieldTarget.PrimePairs.abelian_coefficient_zero
#print axioms FieldTarget.PrimePairs.abelian_test_zero
#print axioms FieldTarget.PrimePairs.abelian_prediction_residual
#print axioms FieldTarget.PrimePairs.nonabelian_not_pullback
#print axioms FieldTarget.PrimePairs.base_degree
#print axioms FieldTarget.PrimePairs.degree_mark_of_split_labels
#print axioms FieldTarget.PrimePairs.weighted_split_residual
#print axioms FieldTarget.PrimePairs.base_test_cannot_represent
#print axioms FieldTarget.PrimePairs.opposite_signs_same_abelian_image
#print axioms FieldTarget.PrimePairs.quotient_residual_formula
#print axioms FieldTarget.PrimePairs.sextic_restriction
#print axioms FieldTarget.PrimePairs.transfer_weighted_primes
