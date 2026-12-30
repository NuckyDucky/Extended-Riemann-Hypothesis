import ArcUniform
import AxisTrim

/-!
## Regularize any fundamental band of at most m^95 pieces
The hypothesis gives no positive lower bound on individual piece widths.
-/
noncomputable section
namespace OrbArithmetic.Varying
open FieldTarget Filter NumberField Real
open OAI.NumberTheory.ExtendedRiemannHypothesis
open Primes DigitSum Resonance Birth
open OAI.NumberTheory.Transcendence.Tensor (Plane)
open OrbArithmetic.Thin
set_option maxHeartbeats 950000
set_option maxRecDepth 5000
set_option linter.concreteInstances false
variable {K : Type} [Field K] [NumberField K] {sa : ScaleParams} {q : ℕ}
variable {Q : DigitPrime K} {s : Scale Q.q sa} {H : ColdPrice K} {J : ColdPrice (ZMod Q.q)}
open AxisInterior
open private shift from AxisTrim
open scoped Classical

private lemma discard (L : Band) {δ b : ℝ} (hd : 0 < δ) (hb : 0 < b)
    (hl : ∀ i ∈ L.intervals, 1/b ≤ i.1) :
    ∃ C : Band, C.carrier ⊆ L.carrier ∧
      (∀ x ∈ C.carrier, Deep L (δ/2) x) ∧
      L.logLength - L.card * (4*b*δ) ≤ C.logLength := by
  let I := L.intervals.filter (fun i => 2*δ < i.2-i.1)
  have sub : I ⊆ L.intervals := Finset.filter_subset ..
  let T : Band := ⟨I,fun i hi => L.pos _ (sub hi),fun i hi => L.lt _ (sub hi),
    fun i hi j hj => L.separated _ (sub hi) _ (sub hj)⟩
  have holds : T.carrier ⊆ L.carrier := by
    intro x hx
    obtain ⟨i,hi,h⟩ := T.mem_carrier.mp hx
    exact L.mem_carrier.mpr ⟨i,sub hi,h⟩
  obtain ⟨C,hc,deep,len,_⟩ := trim T hd hb (fun i hi => hl _ (sub hi))
    (fun _ hi => (Finset.mem_filter.mp hi).2)
  refine ⟨C,hc.trans holds,fun x hx y hy => interior_mono holds (deep x hx y hy),?_⟩
  have loss : L.logLength - L.card * (2*b*δ) ≤ T.logLength := by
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
      have h := shift hb (by positivity : 0 ≤ 2*δ) (hl i hi) (L.lt _ hi).le
        (by linarith only [low])
      linarith only [h]
  have sz : (T.card:ℝ) ≤ L.card := by exact_mod_cast Finset.card_le_card sub
  linarith only [loss,len,mul_le_mul_of_nonneg_right sz (show 0 ≤ 2*b*δ by positivity)]

theorem regular {b m q : ℕ} (hb : 2 ≤ b) (hm : 8 ≤ m) (hle : b ≤ m)
    (L : Band) (fund : L.Fundamental q)
    (dom : L.carrier ⊆ Set.Icc (1/(b:ℝ)) b) (count : L.card ≤ m^95) :
    ∃ C : Band, RegularL b m q L C := by
  have hm8 : 8 ≤ (m:ℝ) := by exact_mod_cast hm
  have hb0 : 0 < (b:ℝ) := by exact_mod_cast (by omega : 0 < b)
  have hm1 : 1 ≤ (m:ℝ) := by linarith
  have hm0 := zero_lt_one.trans_le hm1
  have hl (i) (hi : i ∈ L.intervals) : 1/(b:ℝ) ≤ i.1 :=
    (dom (L.interval_subset hi ⟨le_rfl,(L.lt i hi).le⟩)).1
  obtain ⟨C,sub,deep,len⟩ := discard L (by positivity : 0 < 2 / (m:ℝ)^100) hb0 hl
  refine ⟨C,dom,count.trans (Nat.pow_le_pow_right (by omega) (by decide)),fund,sub,?_,?_⟩
  · intro x hx y hy
    exact deep _ hx _ (hy.trans_eq (by ring))
  have hcost : (L.card:ℝ) * (4*b*(2/(m:ℝ)^100)) ≤ 1/(m:ℝ)^3 := by
    have hcard : (L.card:ℝ) ≤ (m:ℝ)^95 := by exact_mod_cast count
    have hb' : (b:ℝ) ≤ m := by exact_mod_cast hle
    calc
      _ ≤ (m:ℝ)^95 * (4*m*(2/(m:ℝ)^100)) := by gcongr
      _ = 8 / (m:ℝ)^4 := by field_simp; norm_num
      _ ≤ (m:ℝ) / (m:ℝ)^4 := by gcongr
      _ = _ := by field_simp
  rw [fund.length] at len
  exact (sub_le_sub_left hcost _).trans len

#print axioms regular
end OrbArithmetic.Varying
