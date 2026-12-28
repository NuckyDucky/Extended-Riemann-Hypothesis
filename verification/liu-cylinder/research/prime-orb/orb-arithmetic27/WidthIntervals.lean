import WidthTents

/-! ## Keep an arbitrary amount of the combined log length -/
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



structure Family (I : Type) where
  l : I → ℝ
  w : I → ℝ
  pos : ∀ i, 0 < w i
  sep : ∀ i j, i ≠ j → l i + w i ≤ l j ∨ l j + w j ≤ l i

namespace Family

variable {I : Type} (R : Family I)

abbrev left (i : I) := exp (R.l i)
abbrev right (i : I) := exp (R.l i + R.w i)
lemma ordered (i : I) : R.left i < R.right i :=
  exp_lt_exp.mpr (lt_add_of_pos_right _ (R.pos i))

structure Trim where
  e : ℝ
  pos : 0 < e
  thin : ∀ i, 2*e < R.w i

namespace Trim

variable {R : Family I} (T : Trim R)

abbrev lo (i : I) := R.l i + T.e
abbrev hi (i : I) := R.l i + R.w i - T.e
def ends (i : I) := (exp (T.lo i),exp (T.hi i))

lemma above (i : I) : R.l i < T.lo i := lt_add_of_pos_right _ T.pos
lemma under (i : I) : T.hi i < R.l i + R.w i := sub_lt_self _ T.pos
lemma wide (i : I) : T.lo i < T.hi i := by unfold lo hi; linarith only [T.thin i]

lemma disjoint {i j : I} (h : i ≠ j) :
    T.hi i < T.lo j ∨ T.hi j < T.lo i := by
  rcases R.sep i j h with a|a
  · exact .inl ((T.under i).trans (a.trans_lt (T.above j)))
  · exact .inr ((T.under j).trans (a.trans_lt (T.above i)))

lemma inj : Function.Injective T.ends := by
  intro i j eq
  have same : T.lo i = T.lo j := exp_injective (congrArg Prod.fst eq)
  by_contra ne
  rcases T.disjoint ne with h|h
  · exact h.not_ge (same.ge.trans (T.wide i).le)
  · exact h.not_ge (same.le.trans (T.wide j).le)

variable [Fintype I]

def band : Band where
  intervals := Finset.univ.image T.ends
  pos := by
    intro p h
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp h
    exact exp_pos _
  lt := by
    intro p h
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp h
    exact exp_lt_exp.mpr (T.wide i)
  separated := by
    intro p hp q hq ne
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hp
    obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hq
    rcases T.disjoint (i := i) (j := j) (fun h => ne (congrArg T.ends h)) with h|h
    · exact .inl (exp_le_exp.mpr h.le)
    · exact .inr (exp_le_exp.mpr h.le)

lemma loc {x : ℝ} (h : x ∈ T.band.carrier) :
    ∃ i, log x ∈ Set.Icc (T.lo i) (T.hi i) := by
  have hx := T.band.pos_of_mem h
  obtain ⟨p,hp,hx'⟩ := T.band.mem_carrier.mp h
  obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hp
  exact ⟨i,(le_log_iff_exp_le hx).mpr hx'.1,(log_le_iff_le_exp hx).mpr hx'.2⟩

theorem length : T.band.logLength = (∑ i, R.w i) - Fintype.card I * (2*T.e) := by
  have eq : T.band.logLength = ∑ i, (R.w i - 2*T.e) := by
    rw [Band.logLength,band]
    simp only [Finset.sum_image T.inj.injOn,ends,log_exp]
    apply Finset.sum_congr rfl
    intro i _
    unfold lo hi
    ring
  rw [eq,Finset.sum_sub_distrib,Finset.sum_const,Finset.card_univ,nsmul_eq_mul]

end Trim

variable [Fintype I]

theorem inner {x : ℝ} (hx : x < ∑ i, R.w i) :
    ∃ T : Trim R, x ≤ T.band.logLength := by
  have ok : ∀ᶠ e : ℝ in 𝓝[>] 0, ∀ i, 2*e < R.w i := by
    apply eventually_all.mpr
    intro i
    exact ((eventually_lt_nhds (half_pos (R.pos i))).filter_mono nhdsWithin_le_nhds).mono
      fun e h => by linarith only [h]
  have tg : Tendsto (fun e : ℝ => (∑ i, R.w i) - Fintype.card I * (2*e))
      (𝓝[>] 0) (𝓝 (∑ i, R.w i)) := by
    have h : Tendsto (fun e : ℝ => (∑ i, R.w i) - Fintype.card I * (2*e))
        (𝓝[>] 0) (𝓝 ((∑ i, R.w i) - Fintype.card I * (2*(0:ℝ)))) :=
      (by fun_prop : Continuous (fun e : ℝ => (∑ i, R.w i) - Fintype.card I * (2*e))).continuousAt.mono_left nhdsWithin_le_nhds
    simpa only [mul_zero,sub_zero] using h
  obtain ⟨e,he,hk,ht⟩ := ((show ∀ᶠ e in 𝓝[>] (0:ℝ), 0 < e from self_mem_nhdsWithin).and
    (ok.and (tg.eventually (eventually_gt_nhds hx)))).exists
  refine ⟨⟨e,he,hk⟩,?_⟩
  rw [Trim.length]
  exact ht.le

end Family

#print axioms Family.Trim.inj
#print axioms Family.Trim.length
#print axioms Family.inner
end OrbArithmetic.Width.Intervals
