import OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Select.Dominance
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# A deterministic leading slope at the origin

The Gaussian score and final interval interface are from OpenAI math,
Primes/Select/Dominance, revision 0a7d702ba75db81ba09de7600adeefcd637588c1,
Apache-2.0. Maximize the intercept first, then the slope. Each competitor
contributes one explicit bound on a common positive radius.
-/
namespace FieldTarget.OrbitLeader
open scoped ComplexConjugate
open OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Selection (score)

private theorem margin {D e d v : ℝ} (hd : d ≤ 1) (hv : 0 ≤ v)
    (hr : v ≤ D / (1 + |e|)) : d*v ≤ D + e*v := by
  have h := (le_div_iff₀ (by positivity)).mp hr
  have hlo := mul_le_mul_of_nonneg_right (neg_abs_le e) hv
  linarith only [h,hlo,mul_le_mul_of_nonneg_right hd hv]

private theorem affine (c v : ℝ) (z : ℂ) :
    score c z v = score c z 0 + (1-z.re)*v := by unfold score; ring

variable {c : ℝ} {S : Finset ℂ}

/-- One fixed leader gives a linear gap on the entire interval starting at zero. -/
theorem linear_lead (hc : 0 < c) {B : ℝ} {ρ : ℂ} (hρ : ρ ∈ S)
    (hB : B < score c ρ 0) :
    ∃ z ∈ S, ∃ d : ℝ, 0 < d ∧ ∀ v ∈ Set.Icc 0 d, B + d*v ≤ score c z v ∧
      ∀ w ∈ S, w ≠ z → w ≠ conj z → score c w v + d*v ≤ score c z v := by
  classical
  obtain ⟨p,hp,hmax⟩ := S.exists_max_image (fun w => score c w 0) ⟨ρ,hρ⟩
  let top := S.filter (fun w => score c w 0 = score c p 0)
  have ht : p ∈ top := Finset.mem_filter.mpr ⟨hp,rfl⟩
  obtain ⟨z,hzt,hmin⟩ := top.exists_min_image Complex.re ⟨p,ht⟩
  obtain ⟨hz,he⟩ := Finset.mem_filter.mp hzt
  have hbest (w : ℂ) (hw : w ∈ S) : score c w 0 ≤ score c z 0 :=
    (hmax w hw).trans_eq he.symm
  have hlead := hB.trans_le (hbest ρ hρ)
  let R := (S.erase z).erase (conj z)
  let D (w : ℂ) := score c z 0 - score c w 0
  let e (w : ℂ) := w.re - z.re
  let limit (w : ℂ) := if D w = 0 then e w else D w / (1 + |e w|)
  have hlim (w : ℂ) (hw : w ∈ R) : 0 < limit w := by
    obtain ⟨hnc,hw'⟩ := Finset.mem_erase.mp hw
    obtain ⟨hnz,hwS⟩ := Finset.mem_erase.mp hw'
    unfold limit
    split
    · rename_i h
      have heq : score c z 0 = score c w 0 := sub_eq_zero.mp h
      have hwtop : w ∈ top := Finset.mem_filter.mpr ⟨hwS,heq.symm.trans he⟩
      apply sub_pos.mpr
      refine (hmin w hwtop).lt_of_ne ?_
      intro hre
      unfold score at heq
      rw [hre] at heq
      have him : w.im ^ 2 = z.im ^ 2 := by
        apply mul_left_cancel₀ hc.ne'
        linarith only [heq]
      rcases sq_eq_sq_iff_eq_or_eq_neg.mp him with hs | hs
      · exact hnz (Complex.ext hre.symm hs)
      · exact hnc (Complex.ext hre.symm hs)
    · rename_i h
      have hD : 0 < D w := (sub_nonneg.mpr (hbest w hwS)).lt_of_ne (Ne.symm h)
      exact div_pos hD (by positivity)
  let cap := min 1 ((score c z 0 - B) / (1 + |1-z.re|))
  have hcap : 0 < cap := by unfold cap; positivity
  let bounds := insert cap (R.image limit)
  have hmem : cap ∈ bounds := Finset.mem_insert_self _ _
  obtain ⟨d,hd,hsmall⟩ := bounds.exists_min_image id ⟨cap,hmem⟩
  have hd0 : 0 < d := by
    rcases Finset.mem_insert.mp hd with rfl | him
    · exact hcap
    obtain ⟨w,hw,rfl⟩ := Finset.mem_image.mp him
    exact hlim w hw
  have hdc : d ≤ cap := hsmall _ hmem
  obtain ⟨hd1,hdB⟩ := le_min_iff.mp hdc
  refine ⟨z,hz,d,hd0,?_⟩
  rintro v ⟨hv,hvd⟩
  rw [affine c v z]
  constructor
  · linarith only [margin hd1 hv (hvd.trans hdB)]
  intro w hw hnz hnc
  have hwr : w ∈ R := Finset.mem_erase.mpr ⟨hnc,Finset.mem_erase.mpr ⟨hnz,hw⟩⟩
  have hdl : d ≤ limit w := hsmall _ (Finset.mem_insert_of_mem (Finset.mem_image_of_mem limit hwr))
  have hgap : d*v ≤ D w + e w*v := by
    unfold limit at hdl
    split at hdl
    · rename_i h
      rw [h,zero_add]
      exact mul_le_mul_of_nonneg_right hdl hv
    · exact margin hd1 hv (hvd.trans hdl)
  rw [affine c v w]
  unfold D e at hgap
  linarith only [hgap]

theorem leading_score (hc : 0 < c) {B radius : ℝ} (hr : 0 < radius)
    {ρ : ℂ} (hρ : ρ ∈ S) (hB : B < score c ρ 0) :
    ∃ z ∈ S, ∃ a b gap, 0 < a ∧ a < b ∧ b < radius ∧ 0 < gap ∧
      ∀ v ∈ Set.Icc a b, B + gap ≤ score c z v ∧
        ∀ w ∈ S, w ≠ z → w ≠ conj z → score c w v + gap ≤ score c z v := by
  obtain ⟨z,hz,d,hd,h⟩ := linear_lead hc hρ hB
  let b := min (radius/2) d
  have hb : 0 < b := by unfold b; positivity
  have hbr : b < radius := (min_le_left ..).trans_lt (half_lt_self hr)
  refine ⟨z,hz,b/2,b,d*(b/2),half_pos hb,half_lt_self hb,hbr,
    mul_pos hd (half_pos hb),?_⟩
  rintro v ⟨hl,hu⟩
  obtain ⟨ht,hs⟩ := h v ⟨(half_pos hb).le.trans hl,hu.trans (min_le_right ..)⟩
  have hm := mul_le_mul_of_nonneg_left hl hd.le
  exact ⟨(add_le_add_right hm _).trans ht,
    fun w hw hwz hwc => (add_le_add_right hm _).trans (hs w hw hwz hwc)⟩

end FieldTarget.OrbitLeader

#print axioms FieldTarget.OrbitLeader.linear_lead
#print axioms FieldTarget.OrbitLeader.leading_score
