import DottieShell
import LiuAverageHeight

/-! The marked height is a scalar. The signed analytic bounds use both a
vertical cutoff and a horizontal shift of a complex contour. -/
noncomputable section
namespace FieldTarget.Calibration
open Real Set Filter Topology NumberField LiuPrime LiuAverage
open SuperZeta.StirlingCorrection (archivedDottieMidIm archivedDottieFlank
  dottieFlankWidth dottieFlankHeight dottieFlankAtHeight dottieFlankAtHeight_pos
  dottieFlankHeight_inverse dottieFlankHeight_strictAntiOn dottieHeight_enclosure)

abbrev H₀ := SuperZeta.StirlingCorrection.dottieHeight

/-- The phase sequence and its inverse use the same nonzero calibration.
Changing both together leaves every factorial row identical. -/
def rowAt (H : ℝ) (d D : ℕ) (δ T : ℝ) (i : ℕ) (P : Finset Nat.Primes) (n : ℕ) :=
  let m := decode H n
  ∑ p ∈ P, kernel d δ T i p *
    ((m.factorization p.val : ℝ) - theta * (m.gcd D).factorization p.val)

theorem same_rows {H : ℝ} (h : H ≠ 0) (d D : ℕ) (δ T : ℝ) (i : ℕ) (P : Finset Nat.Primes) :
    rowAt H d D δ T i P = paintRow d D δ T i P := by
  funext n
  simp only [rowAt,paintRow,decode_eq h,decode_eq dottie_pos.ne']

def Edges (δ r H : ℝ) : Prop :=
  ∃ a : ℝ, 0 < a ∧ a ≤ r ∧ ∃ᶠ T : ℝ in atTop,
    ∀ i : ℕ, (i:ℝ)/T ≤ δ*T →
    -(T-(i:ℝ)/T)*r + beta δ*T/2*r^2 ≤ -(rate δ*T) ∧
    (T-(i:ℝ)/T)*a + beta δ*T/2*a^2 - (beta δ*T/2-1)*H^2 ≤ -(rate δ*T)

theorem exact_edges {δ r H : ℝ} (hd : 0 < δ) (hδ : δ ≤ 1/16)
    (hr : 0 < r) (hr' : r ≤ 1) :
    Edges δ r H ↔ rate δ ≤ (1-δ)*r-beta δ/2*r^2 ∧
      10^12*(1-6*δ) < (δ*H)^2 := by
  rw [Edges,edges_iff hd hδ hr hr',height_threshold]

theorem shallow {δ r H : ℝ} (hd : 0 < δ) (hδ : δ ≤ 1/16)
    (hr : 0 < r) (hr' : r ≤ 1) (h : Edges δ r H) : rate δ < r := by
  have hb := (mesh_width hd hδ).1
  have he := ((exact_edges hd hδ hr hr').mp h).1
  nlinarith [mul_pos hd hr,mul_pos hb (sq_pos_of_pos hr)]

/-- Even the top of the full archived band eventually misses the vertical
requirement for this method, regardless of depth. -/
theorem fixed_band {δ r H : ℝ} (hd : 0 < δ) (hδ : δ ≤ 1/10^7)
    (hr : 0 < r) (hr' : r ≤ 1) (hH : |H| ≤ H₀ + 10^8) : ¬Edges δ r H := by
  have h' : |H| ≤ 5*10^12 := by linarith [dottieHeight_enclosure.2]
  have hx : |δ*H| ≤ 500000 := by
    rw [abs_mul,abs_of_pos hd]
    exact (mul_le_mul hδ h' (abs_nonneg H) (by positivity)).trans (by norm_num)
  intro e
  have ht := ((exact_edges hd (by linarith) hr hr').mp e).2
  have hz := pow_le_pow_left₀ (abs_nonneg (δ*H)) hx 2
  rw [sq_abs] at hz
  linarith

theorem scheduled_edges {δ : ℝ} (hd : 0 < δ) (hδ : δ ≤ 1/16) :
    Edges δ (depth δ) (height δ) := by
  obtain ⟨hb,hb',hr,hr',_⟩ := mesh_width hd hδ
  rw [exact_edges hd hδ hr (by linarith)]
  constructor
  · have hs : depth δ^2 ≤ 1/4 := by nlinarith
    have hm := mul_le_mul_of_nonneg_left hs hb.le
    unfold rate depth at *
    linarith [sq_nonneg δ,show beta δ ≤ δ^2 by unfold beta; linarith [sq_nonneg δ]]
  · rw [height,mul_div_cancel₀ _ hd.ne']
    linarith

def select (δ : ℝ) := dottieFlankAtHeight archivedDottieMidIm (height δ)

theorem selected {δ : ℝ} (hd : 0 < δ) (hδ : δ ≤ 1/10^7) :
    0 < select δ ∧ select δ < archivedDottieFlank - dottieFlankWidth ∧
    dottieFlankHeight archivedDottieMidIm (select δ) = height δ ∧
    Edges δ (depth δ) (dottieFlankHeight archivedDottieMidIm (select δ)) := by
  have hy : 0 < archivedDottieMidIm := by norm_num [archivedDottieMidIm]
  have hh : 0 < height δ := by unfold height; positivity
  have hx := dottieFlankAtHeight_pos hy hh
  have he := dottieFlankHeight_inverse hy hh
  refine ⟨hx,?_,he,by unfold select; rw [he]; exact scheduled_edges hd (by linarith)⟩
  let b := archivedDottieFlank - dottieFlankWidth
  have hb : 0 < b := by norm_num [b,archivedDottieFlank,dottieFlankWidth]
  have hg : dottieFlankHeight archivedDottieMidIm b < 10^13 := by
    have hl := Real.one_sub_inv_le_log_of_pos
      (by positivity : 0 < 1+(b/archivedDottieMidIm)^2)
    have hh' : 5/10^15 < log (1+(b/archivedDottieMidIm)^2) := by
      apply lt_of_lt_of_le _ hl
      norm_num [b,archivedDottieMidIm,archivedDottieFlank,dottieFlankWidth]
    rw [dottieFlankHeight,div_lt_iff₀ (by linarith)]
    linarith [Real.pi_lt_four]
  have hc : 10^13 ≤ height δ := by rw [height,le_div_iff₀ hd];linarith
  exact (dottieFlankHeight_strictAntiOn hy).lt_iff_gt hb hx |>.mp
    (hg.trans_le (hc.trans_eq he.symm))

end FieldTarget.Calibration
end
#print axioms FieldTarget.Calibration.same_rows
#print axioms FieldTarget.Calibration.fixed_band
#print axioms FieldTarget.Calibration.scheduled_edges
#print axioms FieldTarget.Calibration.selected
