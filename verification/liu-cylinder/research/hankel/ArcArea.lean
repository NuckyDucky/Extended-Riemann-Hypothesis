import AreaSamples
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

/-!
Replace a curved piece of the two chord errors by two edges.
The second projected coordinate is affine on the piece. The first
coordinate enters through its integral and its two endpoint values.
All areas have the same factor of two as RotationArea.
-/
noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter
namespace FieldTarget.Spire.Orders.RotationArea.Arc

def point (p u : ℝ) : Pt := ((p-u)/3, (2*p+u)/6)

theorem coordinates (p u : ℝ) :
    (point p u).1 + 2*(point p u).2 = p ∧
    2*((point p u).2-(point p u).1) = u := by
  simp only [point]
  constructor <;> ring

theorem determinant (p u q v : ℝ) :
    det (point p u) (point q v) = (p*v-u*q)/6 := by
  simp only [det,point]
  ring

/-- Each arc is reparametrized to [0,1]. The derivative is needed only
in the interior, so the two adjacent arcs may meet at a corner. -/
structure Piece where
  p : ℝ → ℝ
  dp : ℝ → ℝ
  left : ℝ
  right : ℝ
  continuous : ContinuousOn p (Icc 0 1)
  derive : ∀ s ∈ Ioo (0:ℝ) 1, HasDerivAt p (dp s) s
  integrable : IntervalIntegrable dp volume 0 1

namespace Piece
variable (a : Piece)
def du := a.right-a.left
def u (s : ℝ) := a.left+s*a.du
def start := point (a.p 0) a.left
def finish := point (a.p 1) a.right
def mean : ℝ := ∫ s in (0:ℝ)..1, a.p s
def excess := a.mean - (a.p 0 + a.p 1)/2
def control := point (2*a.mean-(a.p 0+a.p 1)/2) ((a.left+a.right)/2)
def rate (s : ℝ) := (a.p s*a.du - a.u s*a.dp s)/6
def signed : ℝ := ∫ s in (0:ℝ)..1, a.rate s
def unsigned : ℝ := ∫ s in (0:ℝ)..1, |a.rate s|

theorem projected_rate (s : ℝ) :
    det (point (a.p s) (a.u s)) (point (a.dp s) a.du) = a.rate s :=
  determinant ..

theorem u_deriv (s : ℝ) : HasDerivAt a.u a.du s := by
  unfold u
  simpa only [one_mul] using ((hasDerivAt_id' s).mul_const a.du).const_add a.left

theorem integral_identity :
    a.signed = (2*a.du*a.mean - a.right*a.p 1 + a.left*a.p 0)/6 := by
  have hp : ContinuousOn a.p (uIcc 0 1) := by
    rw [uIcc_of_le zero_le_one]
    exact a.continuous
  have hu : ContinuousOn a.u (uIcc 0 1) :=
    (show Continuous a.u from continuous_iff_continuousAt.mpr
      (fun s => (a.u_deriv s).continuousAt)).continuousOn
  have hi : IntervalIntegrable (fun _ : ℝ => a.du) volume 0 1 :=
    intervalIntegrable_const
  have hd := intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivAt
    hu hp (fun s _ => a.u_deriv s)
    (fun s hs => a.derive s (by simpa using hs)) hi a.integrable
  have h0 : a.u 0 = a.left := by simp [u]
  have h1 : a.u 1 = a.right := by simp [u,du]
  unfold signed rate mean
  rw [intervalIntegral.integral_div,intervalIntegral.integral_sub
    (hi.continuousOn_mul hp) (a.integrable.continuousOn_mul hu), hd, h0, h1,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_mul_const]
  ring

theorem correction :
    a.signed = det a.start a.finish + a.du*a.excess/3 := by
  rw [integral_identity,start,finish,determinant,excess,du]
  ring

theorem two_edges :
    det a.start a.control + det a.control a.finish = a.signed := by
  rw [integral_identity,start,finish,control,determinant,determinant,du]
  ring

def OneSign : Prop :=
  ((∀ s ∈ Icc (0:ℝ) 1, 0 ≤ a.rate s) ∧
    0 ≤ det a.start a.control ∧ 0 ≤ det a.control a.finish) ∨
  ((∀ s ∈ Icc (0:ℝ) 1, a.rate s ≤ 0) ∧
    det a.start a.control ≤ 0 ∧ det a.control a.finish ≤ 0)

theorem two_costs (h : a.OneSign) :
    |det a.start a.control| + |det a.control a.finish| = a.unsigned := by
  rcases h with ⟨hp,hl,hr⟩ | ⟨hn,hl,hr⟩
  · rw [abs_of_nonneg hl,abs_of_nonneg hr,two_edges,signed,unsigned]
    apply intervalIntegral.integral_congr
    intro s hs
    exact (abs_of_nonneg (hp s (by simpa using hs))).symm
  · rw [abs_of_nonpos hl,abs_of_nonpos hr,← neg_add,two_edges,signed,unsigned,
      ← intervalIntegral.integral_neg]
    apply intervalIntegral.integral_congr
    intro s hs
    exact (abs_of_nonpos (hn s (by simpa using hs))).symm

end Piece
/-- Omit the initial vertex, as in RotationArea.area. -/
def vertices : List Piece → List Pt
  | [] => []
  | a::l => a.control :: a.finish :: vertices l

def joins : Pt → List Piece → Prop
  | _, [] => True
  | p, a::l => p = a.start ∧ joins a.finish l

def oriented (l : List Piece) := ∀ a ∈ l, Piece.OneSign a

theorem total_signed (p : Pt) (l : List Piece) (hj : joins p l) :
    area p (vertices l) = (l.map Piece.signed).sum := by
  induction l generalizing p with
  | nil => simp [area,vertices]
  | cons a l ih =>
    obtain ⟨rfl,h⟩ := hj
    rw [vertices,area,area,← add_assoc,a.two_edges,ih _ h]
    simp

theorem total_unsigned (p : Pt) (l : List Piece) (hj : joins p l) (hs : oriented l) :
    cost p (vertices l) = (l.map Piece.unsigned).sum := by
  induction l generalizing p with
  | nil => simp [cost,vertices]
  | cons a l ih =>
    obtain ⟨rfl,h⟩ := hj
    have h₀ := hs a (List.mem_cons_self ..)
    have ht : oriented l := fun b hb => hs b (List.mem_cons_of_mem _ hb)
    rw [vertices,cost,cost,← add_assoc,a.two_costs h₀,ih _ h ht]
    simp

/-- This bound uses the perimeter of the constructed polygon.
It contains no term for replacing an arc by a chord. -/
theorem fan_two (l : List Piece) (hj : joins 0 l) (hs : oriented l)
    {t : ℝ} (ht : t ≠ 0) (hL : |t| * length 0 (vertices l) ≤ 1/2) :
    |(l.map Piece.unsigned).sum - Samples.fan t 2 0 (vertices l)| ≤
      (l.map Piece.unsigned).sum / 288 := by
  rw [← total_unsigned 0 l hj hs]
  exact Samples.fan_two _ ht hL

theorem recover_signed (l : List Piece) (hj : joins 0 l)
    {t : ℝ} (ht : t ≠ 0) (hL : |t| * length 0 (vertices l) ≤ 2) :
    Tendsto (Samples.estimate (vertices l) t) atTop (nhds (l.map Piece.signed).sum) := by
  rw [← total_signed 0 l hj]
  exact Samples.signed_limit _ ht hL

theorem recover_unsigned (l : List Piece) (hj : joins 0 l) (hs : oriented l)
    {t : ℝ} (ht : t ≠ 0) (hL : |t| * length 0 (vertices l) ≤ 2) :
    Tendsto (fun m => Samples.fan t m 0 (vertices l)) atTop
      (nhds (l.map Piece.unsigned).sum) := by
  rw [← total_unsigned 0 l hj hs]
  exact Samples.unsigned_limit _ ht hL

#print axioms coordinates
#print axioms determinant
#print axioms Piece.projected_rate
#print axioms Piece.u_deriv
#print axioms Piece.integral_identity
#print axioms Piece.correction
#print axioms Piece.two_edges
#print axioms Piece.two_costs
#print axioms total_signed
#print axioms total_unsigned
#print axioms fan_two
#print axioms recover_signed
#print axioms recover_unsigned

end FieldTarget.Spire.Orders.RotationArea.Arc
