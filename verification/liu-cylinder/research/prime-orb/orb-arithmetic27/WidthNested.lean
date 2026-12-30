import WidthEvery
import ArcRegular

/-! ## Two nested trims of one fundamental band -/
noncomputable section
namespace OrbArithmetic.Width.Intervals
open Filter Real Topology NumberField FieldTarget
open OAI.NumberTheory.Transcendence.Tensor OAI.NumberTheory.Transcendence.Arith
open OAI.NumberTheory.ExtendedRiemannHypothesis
open Primes Activation Activation.High
set_option linter.concreteInstances false
set_option maxRecDepth 5000
set_option maxHeartbeats 950000
open OrbArithmetic.Windows
open scoped Classical
open OrbArithmetic.Points OrbArithmetic.Layers
open Activation.Extraction Activation.LowSensors
open OAI.NumberTheory.Transcendence.Tensor



open MeasureTheory

open FieldTarget.AxisInterior
open OrbArithmetic.Varying
open private shift from AxisTrim

variable {m b q : ℕ} {L : Band}

theorem thick {D r : ℝ} (hr : 0 < r) (hd : 0 < D)
    (hl : ∀ i ∈ L.intervals, 1/D ≤ i.1) :
    ∃ T : Band, T.carrier ⊆ L.carrier ∧ T.card ≤ L.card ∧
      (∀ i ∈ T.intervals, 1/D ≤ i.1) ∧ (∀ i ∈ T.intervals, 24*r < i.2-i.1) ∧
      L.logLength - L.card * (D*(24*r)) ≤ T.logLength := by
  let I := L.intervals.filter (fun i => 24*r < i.2-i.1)
  have sub : I ⊆ L.intervals := Finset.filter_subset ..
  let T : Band := ⟨I,fun i hi => L.pos _ (sub hi),fun i hi => L.lt _ (sub hi),
    fun i hi j hj => L.separated _ (sub hi) _ (sub hj)⟩
  have holds : T.carrier ⊆ L.carrier := by
    intro x hx
    obtain ⟨i,hi,h⟩ := T.mem_carrier.mp hx
    exact L.mem_carrier.mpr ⟨i,sub hi,h⟩
  refine ⟨T,holds,Finset.card_le_card sub,fun i hi => hl _ (sub hi),
    fun _ hi => (Finset.mem_filter.mp hi).2,?_⟩
  change (∑ i ∈ L.intervals, (log i.2 - log i.1)) -
    (L.intervals.card:ℝ) * _ ≤ ∑ i ∈ I, (log i.2 - log i.1)
  rw [← nsmul_eq_mul,← Finset.sum_const,← Finset.sum_sub_distrib]
  unfold I
  rw [Finset.sum_filter]
  refine Finset.sum_le_sum ?_
  intro i hi
  split
  · exact sub_le_self _ (by positivity)
  next low =>
    exact sub_nonpos.mpr (shift hd (by positivity : 0 ≤ 24*r) (hl i hi)
      (L.lt _ hi).le (by linarith only [low]))

lemma budget48 (hm : 48 ≤ m) (hle : b ≤ m) (count : L.card ≤ m^95) :
    (L.card:ℝ) * (48*b*(1/(m:ℝ)^100)) ≤ 1/(m:ℝ)^3 := by
  have h48 : 48 ≤ (m:ℝ) := by exact_mod_cast hm
  have hm0 : 0 < (m:ℝ) := by linarith
  have hcard : (L.card:ℝ) ≤ (m:ℝ)^95 := by exact_mod_cast count
  have hb' : (b:ℝ) ≤ m := by exact_mod_cast hle
  calc
    _ ≤ (m:ℝ)^95 * (48*m*(1/(m:ℝ)^100)) := by gcongr
    _ = 48 / (m:ℝ)^4 := by field_simp
    _ ≤ (m:ℝ) / (m:ℝ)^4 := by gcongr
    _ = _ := by field_simp

/-- The same fundamental band and scale support two regular cores.
Their separation is uniform across every retained point. -/
theorem nested (hb : 2 ≤ b) (hm : 48 ≤ m) (hle : b ≤ m)
    (fund : L.Fundamental q) (dom : L.carrier ⊆ Set.Icc (1/(b:ℝ)) b)
    (count : L.card ≤ m^95) :
    ∃ I O : Band, RegularL b m q L I ∧ RegularL b m q L O ∧
      ∀ x ∈ I.carrier, ∀ y : ℝ, |y-x| ≤ 1/(m:ℝ)^100 → y ∈ O.carrier := by
  let r := 1/(m:ℝ)^100
  have hb0 : 0 < (b:ℝ) := by exact_mod_cast (by omega : 0 < b)
  have hm0 : 0 < (m:ℝ) := by exact_mod_cast (by omega : 0 < m)
  have hr : 0 < r := by unfold r;positivity
  obtain ⟨T,sub,sz,hl,hw,good⟩ := thick (L := L) hr hb0
    (fun i hi => (dom (L.interval_subset hi ⟨le_rfl,(L.lt i hi).le⟩)).1)
  rw [fund.length] at good
  have inner {δ : ℝ} (lo : 2*r ≤ δ) (hi : δ ≤ 12*r) :
      ∃ C : Band, RegularL b m q L C ∧ (∀ x ∈ C.carrier, Deep T (δ/2) x) ∧
        (∀ x, Deep T (2*δ) x → x ∈ C.carrier) := by
    obtain ⟨C,hc,deep,len,mem⟩ := trim T (by linarith : 0 < δ) hb0 hl
      (fun i h => by linarith only [hw i h,hi])
    refine ⟨C,⟨dom,count.trans (Nat.pow_le_pow_right (by omega) (by decide)),
      fund,hc.trans sub,?_,?_⟩,deep,mem⟩
    · intro x hx y hy
      exact interior_mono sub (deep x hx y (hy.trans (show r ≤ δ/2 by linarith only [lo])))
    have upper : (T.card:ℝ) * (2*b*δ) ≤ (L.card:ℝ) * (2*b*(12*r)) := by
      have hδ : 0 < δ := by linarith
      gcongr
    have paid : (L.card:ℝ) * (48*b*r) ≤ 1/(m:ℝ)^3 := budget48 hm hle count
    linarith only [paid,good,len,upper]
  obtain ⟨I,i,deep,_⟩ := inner (δ := 12*r) (by linarith) le_rfl
  obtain ⟨O,o,_,mem⟩ := inner (δ := 2*r) le_rfl (by linarith)
  refine ⟨I,O,i,o,?_⟩
  intro x hx y hy
  apply mem
  intro z hz
  apply deep x hx
  rw [show z-x = (z-y)+(y-x) by ring]
  refine (abs_add_le ..).trans ?_
  change |y-x| ≤ r at hy
  linarith only [hz,hy,hr]

#print axioms thick
#print axioms budget48
#print axioms nested
end OrbArithmetic.Width.Intervals
