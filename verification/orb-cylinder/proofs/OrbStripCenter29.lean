import OrbStripOrbit29
import MarkedCap
import Mathlib.Analysis.Real.Cardinality

/-! Both imaginary rays and sharpness of the strip width. The centerline
input is the closed marked-cap theorem, including the two neutral tips. -/

noncomputable section
namespace OrbStrip
open Filter Topology SuperZeta.Reciprocal

def radius (d : ℝ) : ℝ := Real.exp (-Real.sin d)

theorem center_positive {d y : ℝ} (hd : d ∈ Set.Ioo 0 (Real.pi / 2))
    (he : d = Real.cos d) (hy : 0 < y) (hs : y ≤ radius d) :
    captured (Complex.I * (y : ℂ)) := by
  obtain ⟨u,⟨_,_,ht⟩,_⟩ := Cap.center_segment hd he hy hs
  exact captured_of_limit ht

theorem center {d y : ℝ} (hd : d ∈ Set.Ioo 0 (Real.pi / 2))
    (he : d = Real.cos d) (hs : |y| ≤ radius d) :
    captured (Complex.I * (y : ℂ)) := by
  rcases lt_trichotomy y 0 with h | h | h
  · have h' := center_positive hd he (neg_pos.mpr h) (by simpa only [abs_of_neg h] using hs)
    simpa only [Complex.ofReal_neg, mul_neg, neg_neg] using captured_neg h'
  · simpa [h] using captured_zero
  · exact center_positive hd he h (abs_le.mp hs).2

theorem center_re_zero {d : ℝ} {L : ℂ} (hd : d ∈ Set.Ioo 0 (Real.pi / 2))
    (he : d = Real.cos d) (hs : |L.im| ≤ radius d) (hr : L.re = 0) : captured L := by
  have eq : Complex.I * (L.im : ℂ) = L := by
    rw [mul_comm]
    simpa [hr] using Complex.re_add_im L
  simpa only [eq] using center hd he hs

theorem no_wider_strip {d u : ℝ} (hd : d ∈ Set.Ioo 0 (Real.pi / 2))
    (he : d = Real.cos d) (hu : radius d < u) :
    ∃ y ∈ Set.Ioo (radius d) u, ¬ captured (Complex.I * (y : ℂ)) := by
  by_contra hn
  have hc : (Set.Ioo (radius d) u).Countable := by
    refine (Cap.above_countable hd he).mono ?_
    intro y hy
    have hcap : captured (Complex.I * (y : ℂ)) := by
      by_contra bad
      exact hn ⟨y,hy,bad⟩
    obtain ⟨p,_,hp⟩ := hcap
    exact ⟨hy.1,p,hp⟩
  exact (not_le.mpr hu) (Cardinal.Real.Ioo_countable_iff.mp hc)

theorem strip_of_right {d : ℝ} (hd : d ∈ Set.Ioo 0 (Real.pi / 2))
    (he : d = Real.cos d)
    (right : ∀ L : ℂ, 0 < L.re → |L.im| ≤ radius d → captured L)
    (L : ℂ) (hs : |L.im| ≤ radius d) : captured L := by
  rcases lt_trichotomy L.re 0 with h | h | h
  · have h' := right (-L) (by simpa using h) (by simpa using hs)
    simpa only [neg_neg] using captured_neg h'
  · exact center_re_zero hd he hs h
  · exact right L h hs

end OrbStrip

#print axioms OrbStrip.center
#print axioms OrbStrip.no_wider_strip
#print axioms OrbStrip.strip_of_right
