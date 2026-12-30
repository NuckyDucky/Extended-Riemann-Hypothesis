import CylinderPrimePairArithmetic
import AggregateReceiver
import RelativeMass
import AxisLayer
import OrbRows
import OrbGram

/-! The signed cylinder and the derived average on the same primes.
The commutator calculation follows HexWindow.Sextic. The weight
normalization uses GreenInsideLayer and the existing relative mass theorem. -/
noncomputable section
namespace PrimeOrb.Sextic
open FieldTarget FieldTarget.PrimePairs.RelativeSelector AggregateReceiver IntermediateField
open PrimeHorn PrimeHorn.CylinderAudit NumberField
open SuperZetaResearch.Discriminant23SplitMass SuperZetaResearch.LiuComparison
open OAI.NumberTheory.ExtendedRiemannHypothesis OAI.NumberTheory.ExtendedRiemannHypothesis.Primes
open scoped Classical commutatorElement
open private discriminant23_not_dvd_discr from Discriminant23CubicRootTrace
set_option maxHeartbeats 2000000
set_option maxRecDepth 6000

lemma indexTwo {G : Type} [Group G] (H : Subgroup G) (h : H.index = 2) :
    commutator G ≤ H := by
  apply Subgroup.commutator_le.mpr
  intro a _ b _
  have e : ⁅a,b⁆ = a^2 * (a⁻¹*b)^2 * (b⁻¹)^2 := by
    simp only [commutatorElement_def, pow_two]; group
  rw [e]
  exact H.mul_mem (H.mul_mem (H.sq_mem_of_index_two h _) (H.sq_mem_of_index_two h _))
    (H.sq_mem_of_index_two h _)

local notation "K" => Discriminant23GaloisField
local notation "F" => discriminant23QuadraticSubfield

lemma comm23 : commutator Gal(K/ℚ) = (F).fixingSubgroup := by
  have rank : Module.finrank F K = 3 := by
    have t := Module.finrank_mul_finrank ℚ F K
    rw [discriminant23QuadraticSubfield_finrank, discriminant23_galois_field_finrank] at t
    omega
  have order : Nat.card (F).fixingSubgroup = 3 := by
    rw [IsGalois.card_fixingSubgroup_eq_finrank, rank]
  have idx : (F).fixingSubgroup.index = 2 := by
    rw [Subgroup.index_eq_card_div, IsGalois.card_aut_eq_finrank, discriminant23_galois_field_finrank, order]
  have sub := indexTwo _ idx
  apply Subgroup.eq_of_le_of_card_ge sub
  have dvd := Subgroup.card_dvd_of_le sub
  rw [order] at dvd ⊢
  rcases (Nat.dvd_prime (by decide : Nat.Prime 3)).mp dvd with e|e
  · have trivial := Subgroup.eq_bot_of_card_le _ e.le
    have ab := (commutator_eq_bot_iff _).mp trivial
    exact (discriminant23_galois_nonabelian (by constructor)).elim
  · exact e.ge

def inc : (F : Type) →+* K := algebraMap (F : Type) K

theorem count : Fintype.card (Layer inc) = 2 := by
  have e := AxisLayer.degree inc
  rw [discriminant23QuadraticSubfield_finrank,discriminant23_galois_field_finrank] at e
  omega

theorem mean23 : derivedAverage K = AxisLayer.mean inc := by
  let _ : Fintype (S K) := Fintype.ofFinite _
  have fix (g : Gal(K/ℚ)) : (∀ x, g (inc x) = inc x) ↔ g ∈ commutator Gal(K/ℚ) := by
    rw [comm23, IntermediateField.mem_fixingSubgroup_iff]
    exact ⟨fun h x hx => h ⟨x,hx⟩, fun h x => h x.val x.property⟩
  let e : S K ≃ Layer inc := {
    toFun := fun g => ⟨g.val,(fix _).mpr g.property.1,g.property.2⟩
    invFun := fun g => ⟨g.val,(fix _).mp g.property.1,g.property.2⟩
    left_inv := fun _ => rfl
    right_inv := fun _ => rfl }
  funext p
  have eq := Equiv.sum_comp e (fun g => primeWeight g.val p)
  change (Fintype.card (S K) : ℝ)⁻¹ * (∑ g : S K, primeWeight g.val p) = _
  rw [AxisLayer.mean, Fintype.card_congr e, div_eq_inv_mul]
  exact congrArg (fun t : ℝ => (Fintype.card (Layer inc) : ℝ)⁻¹ * t) eq

def tag23 (p : ℕ) : ClassRows.Tag :=
  if rationalPrimeSplitsCompletely K p then 0 else
  if rationalPrimeSplitsCompletely (F : Type) p then 2 else 1

private lemma s0 : ClassRows.std 0 = 2 := by rfl
private lemma s1 : ClassRows.std 1 = 0 := by rfl
private lemma s2 : ClassRows.std 2 = -1 := by rfl
private lemma a0 : ClassRows.turn 0 = 0 := by rfl
private lemma a1 : ClassRows.turn 1 = 0 := by rfl
private lemma a2 : ClassRows.turn 2 = 1/2 := by rfl

theorem signed (P : PlaceChoices) {p : ℕ} (hp : p.Prime) (h23 : p ≠ 23) :
    signedPrimeCoefficient P p = -ClassRows.std (tag23 p) := by
  let : Algebra.IsQuadraticExtension ℚ (F : Type) := ⟨discriminant23QuadraticSubfield_finrank⟩
  have hd := discriminant23_not_dvd_discr hp h23
  have tower := rationalPrimeSplitsCompletely_of_tower (F : Type) K hp hd.1 hd.2
  have h := discriminant23CubicRootCount_eq_split_indicators hp h23
  rw [signedPrimeCoefficient,ite_eq_left (show p.Prime ∧ p ≠ 23 from ⟨hp,h23⟩),
    painted_trace_eq_displayed_roots_sub_one P hp h23,displayed_roots_eq_field_roots hp]
  by_cases hk : rationalPrimeSplitsCompletely K p
  · have hs := tower hk
    norm_num [hk,hs] at h
    have e : (discriminant23CubicRootCount p : ℝ) = 3 := by exact_mod_cast h
    norm_num [e,tag23,s0,s1,s2,hk]
  by_cases hs : rationalPrimeSplitsCompletely (F : Type) p
  · norm_num [hk,hs] at h
    have e : (discriminant23CubicRootCount p : ℝ) = 0 := by exact_mod_cast h
    norm_num [e,tag23,s0,s1,s2,hk,hs]
  · norm_num [hk,hs] at h
    have e : (discriminant23CubicRootCount p : ℝ) = 1 := by exact_mod_cast h
    norm_num [e,tag23,s0,s1,s2,hk,hs]

theorem average (p : Nat.Primes) (h23 : p.val ≠ 23) :
    derivedAverage K p = ClassRows.turn (tag23 p.val) * dLog p := by
  let : Algebra.IsQuadraticExtension ℚ (F : Type) := ⟨discriminant23QuadraticSubfield_finrank⟩
  have hd := discriminant23_not_dvd_discr p.property h23
  have tower := rationalPrimeSplitsCompletely_of_tower (F : Type) K p.property hd.1 hd.2
  rw [mean23,AxisLayer.mean,count]
  simp only [primeWeight,← Finset.sum_mul]
  rw [layer_mass inc p hd.1 hd.2]
  by_cases hk : rationalPrimeSplitsCompletely K p.val
  · norm_num [hk,tower hk,tag23,a0,a1,a2]
  by_cases hs : rationalPrimeSplitsCompletely (F : Type) p.val
  · norm_num [hk,hs,tag23,a0,a1,a2]
    ring
  · norm_num [hk,hs,tag23,a0,a1,a2]

theorem combine (P : PlaceChoices) (p : Nat.Primes) (h23 : p.val ≠ 23) :
    6 * derivedAverage K p =
      (1 + ClassRows.parity (tag23 p.val) + signedPrimeCoefficient P p.val) * dLog p := by
  rw [average p h23,←mul_assoc,ClassRows.split,signed P p.property h23]
  rfl

variable {E V : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [NormedAddCommGroup V] [InnerProductSpace ℂ V]
  [FiniteDimensional ℂ E] [FiniteDimensional ℂ V]

theorem displayed (P : PlaceChoices) (primes : Finset ℕ)
    (good : ∀ p ∈ primes, p.Prime ∧ p ≠ 23) (cells : ℕ → E →ₗ[ℂ] V) :
    (Window.first primes (signedPrimeCoefficient P) cells).singularValues =
    (Window.first primes (fun p => ClassRows.std (tag23 p)) cells).singularValues :=
  Window.first_sv cells fun p hp => signed P (good p hp).1 (good p hp).2

omit [FiniteDimensional ℂ E] [FiniteDimensional ℂ V] in
theorem matrix (P : PlaceChoices) (primes : Finset ℕ)
    (good : ∀ p ∈ primes, p.Prime ∧ p ≠ 23) (cells : ℕ → E →ₗ[ℂ] V) :
    (6:ℝ) • Window.first primes (fun p => ClassRows.turn (tag23 p)) cells =
      Window.first primes (fun _ => 1) cells +
      Window.first primes (fun p => ClassRows.parity (tag23 p)) cells +
      Window.first primes (signedPrimeCoefficient P) cells := by
  rw [Window.first_sign (c := fun p => ClassRows.std (tag23 p)) cells
    (fun p hp => signed P (good p hp).1 (good p hp).2),← sub_eq_add_neg]
  exact Window.three_terms cells fun p _ => ClassRows.split (tag23 p)

#print axioms comm23
#print axioms count
#print axioms mean23
#print axioms signed
#print axioms average
#print axioms combine
#print axioms displayed
#print axioms matrix
end PrimeOrb.Sextic
