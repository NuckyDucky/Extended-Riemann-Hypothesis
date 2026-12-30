import OrbStripCenter29
import OrbStripSeed29
import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Analysis.Complex.ReImTopology
import Mathlib.Analysis.SpecialFunctions.Complex.Arg

/-! Reduction to the two compact edges. The interior maximum in the
parameter is strict because the whole function cannot be constant at
the large radius, as is seen by evaluating at parameter zero. -/

noncomputable section
namespace OrbStrip
open Filter Topology Metric Set Complex Bornology
open scoped ComplexConjugate

def traceDist (L z : ℂ) := dist (ret L z) centerPoint

theorem conj_dist (z : ℂ) : dist (conj z) centerPoint = dist z centerPoint := by
  rw [Complex.dist_conj_comm]
  simp only [centerPoint, Complex.conj_ofReal]

theorem conj_trace (L z : ℂ) : traceDist (conj L) (conj z) = traceDist L z := by
  have h : ret (conj L) (conj z) = conj (ret L z) := by
    simp only [ret,map_mul,map_neg,← Complex.exp_conj]
  rw [traceDist, traceDist, h, conj_dist]

/-- Weak inclusion on the left. Strict inclusion on the top for x>0. -/
structure EdgeBounds (r R : ℝ) : Prop where
  low : 0.85 < R
  high : R ≤ 0.86
  pos : 0 < r
  radius_bound : r ≤ 0.51
  left : ∀ L z : ℂ, L.re = 0 → L.im ∈ Icc 0 r → z ∈ sphere centerPoint R →
    traceDist L z ≤ R
  top : ∀ L z : ℂ, L.re ∈ Ioc 0 32 → L.im = r → z ∈ sphere centerPoint R →
    traceDist L z < R

variable {r R : ℝ}

theorem EdgeBounds.vertical (h : EdgeBounds r R) {L z : ℂ} (hx : L.re = 0)
    (hy : |L.im| ≤ r) (hz : z ∈ sphere centerPoint R) : traceDist L z ≤ R := by
  rcases le_total 0 L.im with h0 | h0
  · exact h.left L z hx ⟨h0,(abs_le.mp hy).2⟩ hz
  rw [← conj_trace]
  exact h.left _ _ (by simpa using hx)
    (by rw [Complex.conj_im]; exact ⟨neg_nonneg.mpr h0, by linarith [(abs_le.mp hy).1]⟩)
    (by rw [mem_sphere, conj_dist]; exact hz)

theorem EdgeBounds.horizontal (h : EdgeBounds r R) {L z : ℂ} (hx : L.re ∈ Ioc 0 32)
    (hy : |L.im| = r) (hz : z ∈ sphere centerPoint R) : traceDist L z < R := by
  rcases (abs_eq h.pos.le).mp hy with h0 | h0
  · exact h.top L z hx h0 hz
  rw [← conj_trace]
  exact h.top _ _ (by simpa using hx) (by rw [Complex.conj_im]; linarith)
    (by rw [mem_sphere, conj_dist]; exact hz)

def rect (r : ℝ) := Ioo 0 32 ×ℂ Ioo (-r) r

theorem EdgeBounds.boundary (h : EdgeBounds r R) {z : ℂ}
    (hz : z ∈ sphere centerPoint R) (L : ℂ) (hL : L ∈ frontier (rect r)) :
    traceDist L z ≤ R := by
  have hp : (0:ℝ) < 32 := by norm_num
  rw [rect, frontier_reProdIm, closure_Ioo hp.ne, frontier_Ioo hp,
    closure_Ioo (neg_lt_self h.pos).ne, frontier_Ioo (neg_lt_self h.pos)] at hL
  rcases hL with ⟨hx,hy⟩ | ⟨hx,hy⟩
  · have hh : |L.im| = r := (abs_eq h.pos.le).mpr (Or.symm hy)
    rcases hx.1.eq_or_lt with h0 | h0
    · exact h.vertical h0.symm hh.le hz
    exact (h.horizontal ⟨h0,hx.2⟩ hh hz).le
  · rcases hx with h0 | h0
    · exact h.vertical h0 (abs_le.mpr hy) hz
    exact (mem_ball.mp (small_mem h.low (right_edge (L := L) (le_of_eq h0.symm)
      ((abs_le.mpr hy).trans h.radius_bound) (sphere_subset_closedBall hz) h.high))).le

theorem EdgeBounds.interior (h : EdgeBounds r R) {L z : ℂ} (hx : L ∈ rect r)
    (hz : z ∈ sphere centerPoint R) : traceDist L z < R := by
  let f : ℂ → ℂ := fun w => ret w z - centerPoint
  have hd : Differentiable ℂ f := by unfold f ret; fun_prop
  have ht (w : ℂ) : ‖f w‖ = traceDist w z := (dist_eq_norm_sub _ _).symm
  have hb : Bornology.IsBounded (rect r) := (isBounded_Ioo _ _).reProdIm (isBounded_Ioo _ _)
  have ho : IsOpen (rect r) := isOpen_Ioo.reProdIm isOpen_Ioo
  have hm (w : ℂ) (hw : w ∈ rect r) : ‖f w‖ ≤ R :=
    Complex.norm_le_of_forall_mem_frontier_norm_le hb hd.diffContOnCl
      (fun u hu => (ht u).trans_le (h.boundary hz u hu)) (subset_closure hw)
  rw [← ht]
  by_contra! hL
  have hl : IsLocalMax (norm ∘ f) L := by
    filter_upwards [ho.mem_nhds hx] with w hw
    exact (hm w hw).trans hL
  have he : f =ᶠ[𝓝 L] (fun _ => f L) :=
    Complex.eventually_eq_of_isLocalMax_norm (Eventually.of_forall hd) hl
  have ha := Complex.analyticOnNhd_univ_iff_differentiable.mpr hd
  have hc : f = (fun _ => f L) := ha.eq_of_eventuallyEq analyticOnNhd_const he
  have he0 : f 0 = f L := congrFun hc 0
  rw [← he0] at hL
  have hv : ‖f 0‖ = (1:ℝ)/4 := by simp [f, ret, center_norm]
  linarith [h.low]

theorem EdgeBounds.inclusion (h : EdgeBounds r R) {L : ℂ}
    (hx : 0 < L.re) (hy : |L.im| ≤ r) :
    MapsTo (ret L) (closedBall centerPoint R) (ball centerPoint R) := by
  rcases lt_or_ge L.re 32 with hl | hl
  · have hd : Differentiable ℂ (fun z => ret L z - centerPoint) := by unfold ret; fun_prop
    have hn : (closedBall centerPoint R).Nonempty :=
      ⟨_, mem_closedBall_self (by linarith [h.low])⟩
    obtain ⟨z,hz,hmax⟩ := Complex.exists_mem_frontier_isMaxOn_norm
      isBounded_closedBall hn hd.diffContOnCl
    rw [frontier_closedBall'] at hz
    have ht : traceDist L z < R := by
      rcases hy.eq_or_lt with hh | hh
      · exact h.horizontal ⟨hx,hl.le⟩ hh hz
      exact h.interior ⟨⟨hx,hl⟩,abs_lt.mp hh⟩ hz
    intro w hw
    rw [mem_ball,dist_eq_norm_sub]
    rw [traceDist,dist_eq_norm_sub] at ht
    exact lt_of_le_of_lt (hmax (subset_closure hw)) ht
  · exact fun _ hz => small_mem h.low (right_edge hl (hy.trans h.radius_bound) hz h.high)

theorem EdgeBounds.strip {d : ℝ} (h : EdgeBounds (radius d) R)
    (hd : d ∈ Ioo 0 (Real.pi / 2)) (he : d = Real.cos d) (L : ℂ)
    (hs : |L.im| ≤ radius d) : captured L := by
  refine strip_of_right hd he ?_ L hs
  intro w hw hy
  obtain ⟨h0,h1⟩ := seeds h.low hw.le (hy.trans h.radius_bound)
  exact capture_by_disk (by linarith [h.low]) (h.inclusion hw hy) h0 h1

end OrbStrip

#print axioms OrbStrip.EdgeBounds.inclusion
#print axioms OrbStrip.EdgeBounds.strip
