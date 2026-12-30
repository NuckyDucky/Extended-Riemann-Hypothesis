import ArcBand

/-! ## Every occupied log cell contributes its full length -/
noncomputable section
namespace OrbArithmetic.Points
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

namespace Tiles
open Finset
variable {S : Set ℝ} {δ L : ℝ}

def ix (δ x : ℝ) : ℤ := ⌊x/δ⌋
def left (δ : ℝ) (j : ℤ) := (j:ℝ) * δ
def tag (δ : ℝ) (j : ℤ) : ℝ × ℝ := (exp (left δ j),exp (left δ j + δ))

lemma tile (hd : 0 < δ) (x : ℝ) : x ∈ Set.Ico (left δ (ix δ x)) (left δ (ix δ x)+δ) := by
  constructor
  · exact (le_div_iff₀ hd).mp (Int.floor_le (x/δ))
  · have t := (div_lt_iff₀ hd).mp (Int.lt_floor_add_one (x/δ))
    rw [add_mul,one_mul] at t
    exact t

lemma get_cells (hd : 0 < δ) (big : ENNReal.ofReal L ≤ volume S) :
    ∃ I : Finset ℤ, (I : Set ℤ) ⊆ ix δ '' S ∧ I.card = ⌈L/δ⌉₊ := by
  rcases (ix δ '' S).finite_or_infinite with h|h
  · have cover : S ⊆ ⋃ j ∈ h.toFinset, Set.Ico (left δ j) (left δ j+δ) := by
      intro x hx
      exact Set.mem_iUnion₂.mpr ⟨ix δ x,h.mem_toFinset.mpr ⟨x,hx,rfl⟩,tile hd x⟩
    have a := big.trans ((measure_mono cover).trans (measure_biUnion_finset_le h.toFinset
      (fun j => Set.Ico (left δ j) (left δ j+δ))))
    simp_rw [Real.volume_Ico,add_sub_cancel_left] at a
    rw [sum_const,nsmul_eq_mul,← ENNReal.ofReal_natCast,
      ← ENNReal.ofReal_mul (by positivity),ENNReal.ofReal_le_ofReal_iff (by positivity)] at a
    obtain ⟨I,sub,count⟩ := Finset.exists_subset_card_eq
      (Nat.ceil_le.mpr ((div_le_iff₀ hd).mpr a))
    exact ⟨I,fun _ hi => h.mem_toFinset.mp (sub hi),count⟩
  · exact h.exists_subset_card_eq _

lemma tag_inj (hd : 0 < δ) : Function.Injective (tag δ) := by
  intro i j e
  have a : (i:ℝ) * δ = (j:ℝ)*δ := exp_injective (congrArg Prod.fst e)
  exact_mod_cast (mul_right_cancel₀ hd.ne' a)

lemma order (hd : 0 < δ) {i j : ℤ} (lt : i < j) : (tag δ i).2 ≤ (tag δ j).1 := by
  apply exp_le_exp.mpr
  have x : (i:ℝ) + 1 ≤ j := by exact_mod_cast (show i+1 ≤ j by omega)
  simpa only [left,add_mul,one_mul] using mul_le_mul_of_nonneg_right x hd.le

def band (hd : 0 < δ) (I : Finset ℤ) : Band where
  intervals := I.image (tag δ)
  pos := by
    intro p hp
    obtain ⟨j,_,rfl⟩ := mem_image.mp hp
    exact exp_pos _
  lt := by
    intro p hp
    obtain ⟨j,_,rfl⟩ := mem_image.mp hp
    exact exp_lt_exp.mpr (lt_add_of_pos_right _ hd)
  separated := by
    intro p hp q hq ne
    obtain ⟨i,_,rfl⟩ := mem_image.mp hp
    obtain ⟨j,_,rfl⟩ := mem_image.mp hq
    have e : i ≠ j := fun h => ne (congrArg _ h)
    exact (lt_or_gt_of_ne e).imp (order hd) (order hd)

lemma band_length (hd : 0 < δ) (I : Finset ℤ) :
    (band hd I).logLength = I.card * δ := by
  simp only [Band.logLength,band,sum_image (tag_inj hd).injOn,tag,log_exp,
    add_sub_cancel_left,sum_const,nsmul_eq_mul]

theorem select (hd : 0 < δ) (_hL : 0 < L) (big : ENNReal.ofReal L ≤ volume S) :
    ∃ (Z : Finset ℝ) (B : Band), Z.card = ⌈L/δ⌉₊ ∧ (∀ z ∈ Z, z ∈ S) ∧
      L ≤ B.logLength ∧ ∀ x ∈ B.carrier, ∃ z ∈ Z, |log x-z| ≤ δ := by
  obtain ⟨I,sub,count⟩ := get_cells hd big
  have some : ∀ i : ℤ, ∃ z, i ∈ I → z ∈ S ∧ ix δ z = i := by
    intro i
    by_cases hi : i ∈ I
    · obtain ⟨x,hx,e⟩ := sub hi
      exact ⟨x,fun _ => ⟨hx,e⟩⟩
    · exact ⟨0,fun h => (hi h).elim⟩
  choose z hz using some
  have inj : Set.InjOn z I := by
    intro i hi j hj he
    exact (hz i hi).2.symm.trans ((congrArg (ix δ) he).trans (hz j hj).2)
  refine ⟨I.image z,band hd I,(card_image_of_injOn inj).trans count,?_,?_,?_⟩
  · intro y hy
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hy
    exact (hz i hi).1
  · rw [band_length,count]
    exact (div_le_iff₀ hd).mp (Nat.le_ceil _)
  · intro x hx
    have xp := (band hd I).pos_of_mem hx
    obtain ⟨t,ht,hx⟩ := (band hd I).mem_carrier.mp hx
    obtain ⟨i,hi,rfl⟩ := mem_image.mp ht
    refine ⟨z i,mem_image_of_mem _ hi,?_⟩
    have a := tile hd (z i)
    rw [(hz i hi).2] at a
    have l : left δ i ≤ log x := (le_log_iff_exp_le xp).mpr hx.1
    have r : log x ≤ left δ i+δ := (log_le_iff_le_exp xp).mpr hx.2
    rw [abs_le]
    constructor <;> linarith only [a.1,a.2,l,r]
end Tiles

#print axioms Tiles.get_cells
#print axioms Tiles.band_length
#print axioms Tiles.select
end OrbArithmetic.Points
