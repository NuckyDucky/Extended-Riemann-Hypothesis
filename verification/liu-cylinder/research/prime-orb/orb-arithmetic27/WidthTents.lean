import WidthRow

/-! ## Two straight tents recover every compact inner interval -/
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



variable {a b u v : ℝ}

def tent (ha : 0 < a) (hb : 0 < b) (hu : 0 < u) (hv : 0 < v) : Tent :=
  Tent.straight ⟨u,-(u*a)-a/24⟩ ⟨-v,v*b-a/24⟩
    hu (neg_lt_zero.mpr hv)
    (by change -(u*a)-a/24 < 0; linarith only [mul_pos hu ha,ha])
    (by change -(u*a)-a/24 < v*b-a/24; linarith only [mul_pos hu ha,mul_pos hv hb])

lemma value (ha : 0 < a) (hb : 0 < b) (hu : 0 < u) (hv : 0 < v) (x : ℝ) :
    (tent ha hb hu hv).W x = min (u*(x-a)) (v*(b-x)) - a/24 := by
  rw [tent,Tent.W,Tent.f_straight,Tent.g_straight,Line.mk_apply,Line.mk_apply,
      ← min_sub_sub_right]
  congr 1 <;> ring

lemma window (ha : 0 < a) (ab : a < b) (hu : 0 < u) (hv : 0 < v)
    (edge : ∀ x ∈ Set.Icc a b, min (u*(x-a)) (v*(b-x)) ≤ 2*x/3) :
    (tent ha (ha.trans ab) hu hv).Window a b b := by
  refine ⟨ha,ab,?_,?_,?_,?_⟩
  · simp only [tent,Tent.f_straight,Line.mk_apply]; linarith only [ha]
  · simp only [tent,Tent.f_straight,Tent.g_straight,Line.mk_apply]
    linarith only [mul_lt_mul_of_pos_left ab hv]
  · simp only [tent,Tent.g_straight,Line.mk_apply]; linarith only [ha]
  · intro x
    rw [value]
    rcases le_total x a with hx|hx
    · linarith only [min_le_left (u*(x-a)) (v*(b-x)),
        mul_nonpos_of_nonneg_of_nonpos hu.le (sub_nonpos.mpr hx),ha,ab]
    rcases le_total b x with hy|hy
    · linarith only [min_le_right (u*(x-a)) (v*(b-x)),
        mul_nonpos_of_nonneg_of_nonpos hv.le (sub_nonpos.mpr hy),ha,ab]
    linarith only [edge x ⟨hx,hy⟩,hy,ha,ab]

structure Pair (a b l h : ℝ) where
  t : Bool → Tent
  win : ∀ i, (t i).Window a b b
  under : ∀ i x, x ∈ Set.Icc a b → (t i).W x + a/24 ≤ 3/4*x
  covers : ∀ x, x ∈ Set.Icc l h → ∃ i, 1/4*x < (t i).W x

/-- The two shallow sides add to 2x/3. The two steep sides can be chosen
after the trimming. The price bound never uses these steeper slopes. -/
theorem make {l h : ℝ} (ha : 0 < a) (al : a < l) (lh : l ≤ h) (hb : h < b) :
    Nonempty (Pair a b l h) := by
  have ab := al.trans (lh.trans_lt hb)
  have bp := ha.trans ab
  let u := (2*b/3)/(b-a)
  let v := (2*a/3)/(b-a)
  let U := b/(l-a)
  let V := b/(b-h)
  have hu : 0 < u := div_pos (by positivity) (sub_pos.mpr ab)
  have hv : 0 < v := div_pos (by positivity) (sub_pos.mpr ab)
  have hU : 0 < U := div_pos bp (sub_pos.mpr al)
  have hV : 0 < V := div_pos bp (sub_pos.mpr hb)
  have split (x : ℝ) : u*(x-a) + v*(b-x) = 2*x/3 := by
    have hs := (sub_pos.mpr ab).ne'
    unfold u v
    field_simp
    ring
  have left (x : ℝ) (hx : x ∈ Set.Icc a b) :
      min (U*(x-a)) (v*(b-x)) ≤ 2*x/3 := by
    linarith only [min_le_right (U*(x-a)) (v*(b-x)),split x,
      mul_nonneg hu.le (sub_nonneg.mpr hx.1)]
  have right (x : ℝ) (hx : x ∈ Set.Icc a b) :
      min (u*(x-a)) (V*(b-x)) ≤ 2*x/3 := by
    linarith only [min_le_left (u*(x-a)) (V*(b-x)),split x,
      mul_nonneg hv.le (sub_nonneg.mpr hx.2)]
  let t : Bool → Tent := fun i =>
    if i then tent ha bp hu hV else tent ha bp hU hv
  refine ⟨⟨t,?_,?_,?_⟩⟩
  · intro i
    cases i
    · exact window ha ab hU hv left
    · exact window ha ab hu hV right
  · intro i x hx
    cases i
    · change (tent ha bp hU hv).W x + a/24 ≤ _
      rw [value]; linarith only [left x hx,hx.1,ha]
    · change (tent ha bp hu hV).W x + a/24 ≤ _
      rw [value]; linarith only [right x hx,hx.1,ha]
  · intro x hx
    have ax := al.trans_le hx.1
    have xb := hx.2.trans_lt hb
    rcases le_total (u*(x-a)) (v*(b-x)) with ord|ord
    · refine ⟨false,?_⟩
      change 1/4*x < (tent ha bp hU hv).W x
      rw [value,lt_sub_iff_add_lt,lt_min_iff]
      have big : U*(l-a) = b := div_mul_cancel₀ _ (sub_pos.mpr al).ne'
      constructor
      · linarith only [big,mul_le_mul_of_nonneg_left (sub_le_sub_right hx.1 a) hU.le,
          ax,xb,ha]
      · linarith only [ax,ha,split x,ord]
    · refine ⟨true,?_⟩
      change 1/4*x < (tent ha bp hu hV).W x
      rw [value,lt_sub_iff_add_lt,lt_min_iff]
      have big : V*(b-h) = b := div_mul_cancel₀ _ (sub_pos.mpr hb).ne'
      constructor
      · linarith only [ax,ha,split x,ord]
      · linarith only [big,mul_le_mul_of_nonneg_left (sub_le_sub_left hx.2 b) hV.le,ax,xb,ha]

/-- One choice of side must work for all nearby y at a given x. -/
theorem Pair.buffer {l h : ℝ} (P : Pair a b (exp l) (exp h)) :
    ∃ η : ℝ, 0 < η ∧ ∀ x ∈ Set.Icc l h, ∃ i, ∀ y : ℝ, 0 < y →
      |log y - x| ≤ η → Windows.slope 0 * y ≤ (P.t i).W y := by
  let U := fun i => {x : ℝ | 1/4*exp x < (P.t i).W (exp x)}
  have op (i) : IsOpen (U i) := isOpen_lt
    (continuous_const.mul continuous_exp) ((P.t i).continuous_W.comp continuous_exp)
  have sub : Set.Icc l h ⊆ ⋃ i, U i := by
    intro x hx
    obtain ⟨i,hi⟩ := P.covers (exp x) ⟨exp_le_exp.mpr hx.1,exp_le_exp.mpr hx.2⟩
    exact Set.mem_iUnion.mpr ⟨i,hi⟩
  obtain ⟨δ,hd,k⟩ := lebesgue_number_lemma_of_metric isCompact_Icc op sub
  refine ⟨δ/2,half_pos hd,?_⟩
  intro x hx
  obtain ⟨i,sel⟩ := k x hx
  refine ⟨i,?_⟩
  intro y hy near
  have h : 1/4*exp (log y) < (P.t i).W (exp (log y)) :=
    sel (show log y ∈ Metric.ball x δ from Metric.mem_ball.mpr
      (by rw [Real.dist_eq]; exact near.trans_lt (half_lt_self hd)))
  rw [exp_log hy] at h
  exact (mul_le_mul_of_nonneg_right (slope_high 0) hy.le).trans h.le

#print axioms value
#print axioms window
#print axioms make
#print axioms Pair.buffer
end OrbArithmetic.Width.Intervals
