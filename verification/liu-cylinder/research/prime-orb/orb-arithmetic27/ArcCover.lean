import ArcCenter
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-! ## Packing of arbitrary sets of high points in logarithmic coordinates -/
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

def Separated (S : Set ℝ) (ρ : ℝ) (Z : Finset ℝ) : Prop :=
  (∀ z ∈ Z, z ∈ S) ∧ (∀ z ∈ Z, ∀ y ∈ Z, z ≠ y → 2*ρ ≤ |z-y|)

theorem packing_cover (S : Set ℝ) {ρ N : ℝ} (hp : 0 < ρ)
    (h : ∀ Z, Separated S ρ Z → (Z.card:ℝ) < N) :
    ∃ Z, Separated S ρ Z ∧ (Z.card:ℝ) < N ∧
      S ⊆ ⋃ z ∈ Z, Set.Icc (z-2*ρ) (z+2*ρ) := by
  let I := {k : ℕ | ∃ Z, Separated S ρ Z ∧ Z.card = k}
  have bd : BddAbove I := by
    refine ⟨⌈N⌉₊,?_⟩
    rintro _ ⟨Z,hz,rfl⟩
    exact_mod_cast (h Z hz).le.trans (Nat.le_ceil N)
  have non : I.Nonempty := ⟨0,∅,by simp [Separated]⟩
  obtain ⟨Z,hs,hZ⟩ := Nat.sSup_mem non bd
  refine ⟨Z,hs,h Z hs,?_⟩
  intro x hx
  by_contra out
  have far : ∀ y ∈ Z, 2*ρ ≤ |x-y| := by
    intro y hy
    by_contra! near
    apply out
    rw [Set.mem_iUnion₂]
    exact ⟨y,hy,by have ⟨l,r⟩ := abs_lt.mp near; constructor <;> linarith⟩
  have fresh : x ∉ Z := by
    intro hx'
    have := far x hx'
    rw [sub_self,abs_zero] at this
    linarith
  have ok : Separated S ρ (insert x Z) := by
    constructor
    · intro y hy
      rcases Finset.mem_insert.mp hy with rfl|h'
      · exact hx
      exact hs.1 y h'
    intro z hz y hy hne
    rcases Finset.mem_insert.mp hz with rfl|hz0 <;>
      rcases Finset.mem_insert.mp hy with rfl|hy0
    · exact False.elim (hne rfl)
    · exact far _ hy0
    · rw [abs_sub_comm]; exact far _ hz0
    · exact hs.2 _ hz0 _ hy0 hne
  have mx : (insert x Z).card ≤ sSup I := le_csSup bd ⟨_,ok,rfl⟩
  rw [Finset.card_insert_of_notMem fresh,← hZ] at mx
  exact (Nat.not_succ_le_self _) mx

theorem packing_volume (S : Set ℝ) {ρ N : ℝ} (hp : 0 < ρ)
    (h : ∀ Z, Separated S ρ Z → (Z.card:ℝ) < N) :
    volume S < ENNReal.ofReal (4*ρ*N) := by
  obtain ⟨Z,_,hz,sub⟩ := packing_cover S hp h
  refine lt_of_le_of_lt ((measure_mono sub).trans
    (measure_biUnion_finset_le Z (fun z => Set.Icc (z-2*ρ) (z+2*ρ)))) ?_
  simp_rw [Real.volume_Icc,show ∀ z : ℝ, z+2*ρ-(z-2*ρ)=4*ρ from fun z => by ring]
  rw [Finset.sum_const,nsmul_eq_mul,← ENNReal.ofReal_natCast,
    ← ENNReal.ofReal_mul (Nat.cast_nonneg _),mul_comm (Z.card:ℝ)]
  have hn := lt_of_le_of_lt (Nat.cast_nonneg _) hz
  exact (ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr
    (mul_lt_mul_of_pos_left hz (by positivity))

#print axioms packing_volume
end OrbArithmetic.Points
