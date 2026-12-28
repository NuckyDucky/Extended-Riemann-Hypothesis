import WidthUnion
import WidthExcess

/-! ## An exceptional set for every location and every positive width -/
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

variable {K : Type} [Field K] [NumberField K] {sa : ScaleParams}
  {q : ℕ} {s : Scale q sa} {E : ℝ}

def threshold (d : ℕ) (E : ℝ) := E + 2 + log (8 * max 1 (2*((d:ℝ)*E)))

def sustained (s : Scale q sa) (g : Gal(K/ℚ)) (E : ℝ) (i : Segment) : Prop :=
  ∀ x ∈ Set.Icc i.l i.r,
    HighPoint s (Module.finrank ℚ K) (primeWeight g)
      (threshold (Module.finrank ℚ K) E - log i.len) x

def exceptional (s : Scale q sa) (g : Gal(K/ℚ)) (E : ℝ) : Set ℝ :=
  Segment.covered (sustained s g E)

lemma payment {A w u : ℝ} (ha : 0 < A) (hw : 0 < w) (hu : u ≤ 1) :
    8 * exp (u+1-(2+log (8*A)-log w)) ≤ w/A := by
  calc
    _ ≤ 8 * exp (log w - log (8*A)) := by
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      exact exp_le_exp.mpr (by linarith only [hu])
    _ = w/A := by rw [exp_sub,exp_log hw,exp_log (by positivity)]; field_simp

/-- The entire union of sustained intervals costs at most dE, including endpoints.
The price for a short interval of width w has exactly one log(1/w). -/
theorem Bound.exceptional_le (b : Bound K s E) (he : 0 < E) (g : Gal(K/ℚ)) :
    volume (exceptional s g E) ≤ ENNReal.ofReal ((Module.finrank ℚ K:ℝ)*E) := by
  let d := Module.finrank ℚ K
  let L := (d:ℝ)*E
  let A := max 1 (2*L)
  have hL : 0 < L := mul_pos (by exact_mod_cast Module.finrank_pos) he
  have hA : 0 < A := lt_of_lt_of_le zero_lt_one (le_max_left ..)
  refine Segment.total _ hL ?_
  rintro c ⟨I,inst,R,f,hot,_,left,right,len,cap⟩
  let r : I → ℝ := fun j => 2+log (8*A) - log (f j).len
  have high : R.Hot s d g E r := by
    intro j x hx
    have h := hot j x ⟨(left _).trans hx.1,hx.2.trans (right _)⟩
    rw [show E + r j = threshold d E - log (f j).len from
      by unfold threshold r A L;ring]
    exact h
  have cost := b R g r len high
  apply cost.not_ge
  rw [Family.Trim.total, Finset.mul_sum]
  calc
    _ ≤ ∑ j, (f j).len / A := by
      apply Finset.sum_le_sum
      intro j _
      have h : R.w j ≤ 1 := by linarith only [left j,right j,(f j).cap]
      exact payment hA (sub_pos.mpr (f j).lt) h
    _ ≤ 1 := by rw [← Finset.sum_div];exact (div_le_one hA).mpr cap

/-- Every point of a long interval is in a unit subinterval. -/
lemma fit {a b x : ℝ} (ab : a < b) (hx : x ∈ Set.Icc a b) :
    ∃ i : Segment, a ≤ i.l ∧ i.r ≤ b ∧ x ∈ Set.Icc i.l i.r ∧ i.len = min (b-a) 1 := by
  let w := min (b-a) 1
  let l := max a (x-w)
  have pos : 0 < w := lt_min (sub_pos.mpr ab) zero_lt_one
  have small : w ≤ b-a := min_le_left ..
  have bound : l ≤ b-w := max_le (by linarith only [small]) (sub_le_sub_right hx.2 _)
  have eq : l+w-l = w := by ring
  refine ⟨⟨l,l+w,lt_add_of_pos_right l pos,eq.trans_le (min_le_right ..)⟩,
    le_max_left ..,?_,⟨max_le hx.1 (sub_le_self _ pos.le),?_⟩,eq⟩
  · exact le_sub_iff_add_le.mp bound
  · exact sub_le_iff_le_add.mp (le_max_right ..)

theorem outside (g : Gal(K/ℚ)) {a b x : ℝ} (ab : a < b) (dom : exp b ≤ s.b/s.X)
    (hx : x ∈ Set.Icc a b) (out : x ∉ exceptional s g E) :
    ∃ y ∈ Set.Icc a b, s.core.weight (exp y) (primeWeight g) <
      log q/Module.finrank ℚ K + (threshold (Module.finrank ℚ K) E - log (min (b-a) 1))/s.m := by
  obtain ⟨i,hl,hr,hin,eq⟩ := fit ab hx
  by_contra! high
  apply out
  refine ⟨i,?_,hin⟩
  intro y hy
  rw [eq]
  exact ⟨(exp_le_exp.mpr (hy.2.trans hr)).trans dom,
    high _ ⟨hl.trans hy.1,hy.2.trans hr⟩⟩

#print axioms payment
#print axioms Bound.exceptional_le
#print axioms fit
#print axioms outside
end OrbArithmetic.Width.Intervals
