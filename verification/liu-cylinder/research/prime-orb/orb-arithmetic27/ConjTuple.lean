import ConjSupply
import LayerInstall

/-! ## Rotate all lanes and retain their actual destinations -/
noncomputable section
namespace OrbArithmetic.Directions
open Filter Real NumberField FieldTarget
open OAI.NumberTheory.Transcendence.Tensor
open OAI.NumberTheory.ExtendedRiemannHypothesis
open Primes Activation Activation.High Activation.Extraction Activation.LowSensors
open OrbArithmetic.Windows
open scoped Topology Classical
set_option linter.concreteInstances false
set_option maxRecDepth 6000
set_option maxHeartbeats 950000
open MeasureTheory
open OrbArithmetic.Points OrbArithmetic.Layers
open OAI.NumberTheory.Transcendence.Arith

variable {K L : Type} [Field K] [NumberField K] {n k : ℕ}
    {Γ : Finset (Gal(K/ℚ))} {y : Fin n → L → 𝓞 K} {g : Gal(K/ℚ)}

def rotations (Γ : Finset (Gal(K/ℚ))) (y : Fin n → L → 𝓞 K) (k : ℕ) : Prop :=
  ∀ j, ∃ Λ : Finset (Gal(K/ℚ)), Λ.card = k ∧
    ∀ a ∈ Λ, ∃ b ∈ Γ, ∃ i, a • y j = b • y i

lemma direct (Γ : Finset (Gal(K/ℚ))) (y : Fin n → L → 𝓞 K) :
    rotations Γ y Γ.card :=
  fun j => ⟨Γ,rfl,fun a ha => ⟨a,ha,j,rfl⟩⟩

def lab (Γ : Finset (Gal(K/ℚ))) (n : ℕ) :
    Fin (Γ.card*n) ≃ ↥Γ × Fin n := (Fintype.equivFinOfCardEq (by simp)).symm

def group (Γ : Finset (Gal(K/ℚ))) (y : Fin n → L → 𝓞 K)
    (j : Fin (Γ.card*n)) := (lab Γ n j).1.val • y (lab Γ n j).2

lemma member (hg : g ∈ Γ) (y : Fin n → L → 𝓞 K) (i : Fin n) :
    ∃ j, group Γ y j = g • y i := by
  refine ⟨(lab Γ n).symm (⟨g,hg⟩,i),?_⟩
  rw [group,Equiv.apply_symm_apply]

lemma rotations.available (rot : rotations Γ y k) (j : Fin (Γ.card*n)) :
    ∃ Ω : Finset (Gal(K/ℚ)), Ω.card = k ∧
      ∀ u ∈ Ω, ∃ j', u • group Γ y j = group Γ y j' := by
  let c := (lab Γ n j).1.val
  obtain ⟨Λ,hΛ,h⟩ := rot (lab Γ n j).2
  have inj : Function.Injective (fun a => a * c⁻¹) := mul_left_injective _
  refine ⟨Λ.image (fun a => a * c⁻¹), (Finset.card_image_of_injective _ inj).trans hΛ,?_⟩
  intro u hu
  obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hu
  obtain ⟨b,hb,i,he⟩ := h a ha
  obtain ⟨i',hi'⟩ := member hb y i
  refine ⟨i',?_⟩
  change (a*c⁻¹) • (c • y (lab Γ n j).2) = _
  rw [hi',← he]
  funext u
  apply Subtype.ext
  change a (c.symm (c _)) = a _
  rw [AlgEquiv.symm_apply_apply]

lemma restrict_back {T : Sensors (𝓞 K) L} {B : Band} {j : ℕ} (hg : g ∈ Γ)
    (h : Backs T (group Γ y) B j) : Backs T (fun l => g • y l) B j := by
  obtain ⟨η,hη,h⟩ := h
  refine ⟨η,hη,?_⟩
  intro x hx l
  obtain ⟨i,hi⟩ := member hg y l
  simpa only [hi] using h x hx i

def orbit (g : Gal(K/ℚ)) : Finset (Gal(K/ℚ)) :=
  Finset.univ.image (fun a : Gal(K/ℚ) => a*g*a⁻¹)

lemma self_mem (g : Gal(K/ℚ)) : g ∈ orbit g :=
  Finset.mem_image.mpr ⟨1,Finset.mem_univ _,by simp⟩

lemma hot_orbit {q : ℕ} {P : ScaleParams} {s : Scale q P} {F : ℝ}
    (h : BandExcess s g F) : ∀ a ∈ orbit g, BandExcess s a F := by
  intro a ha
  obtain ⟨u,_,rfl⟩ := Finset.mem_image.mp ha
  unfold Layers.BandExcess
  rw [mul_inv_rev,mul_inv_rev,inv_inv,← mul_assoc, PrimePairs.FrobeniusConjugacy.primeWeight_conj]
  exact h

#print axioms direct
#print axioms member
#print axioms rotations.available
#print axioms restrict_back
#print axioms self_mem
#print axioms hot_orbit
end OrbArithmetic.Directions
