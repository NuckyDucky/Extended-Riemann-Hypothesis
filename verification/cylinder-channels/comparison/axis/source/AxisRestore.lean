import AxisTrim
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Reusing a fixed fundamental band at arbitrarily high precision

Use the Scale and RegularL predicates in OpenAI math, Primes/Scale,
revision 0a7d702ba75db81ba09de7600adeefcd637588c1, Apache-2.0.
Every point within half the original buffer of the original core
survives in all the new cores. The fundamental band is unchanged.
-/
namespace FieldTarget.AxisInterior
open Real Filter Topology
open OAI.NumberTheory.ExtendedRiemannHypothesis.Primes

private theorem enough {N b m : ℝ} (hm : 1 ≤ m) (h : 4*N*b ≤ m) :
    N * (2*b*(2/m^100)) ≤ 1/m^3 := by
  have hp : 0 < m := zero_lt_one.trans_le hm
  have h' : 4*N*b ≤ m^97 := h.trans (le_self_pow₀ hm (by decide))
  rw [← mul_div_assoc, ← mul_div_assoc, div_le_div_iff₀ (by positivity) (by positivity)]
  have he : m^100 = m^97*m^3 := by rw [← pow_add]
  linarith only [he,mul_le_mul_of_nonneg_right h' (show 0 ≤ m^3 by positivity)]

theorem restore {q : ℕ} {P : ScaleParams} (s : Scale q P) :
    ∀ᶠ m : ℕ in atTop, ∀ b : ℕ, s.b ≤ b →
      ∃ C : Band, RegularL b m q s.L C ∧
        ∀ x ∈ s.core.carrier, ∀ y : ℝ, |y-x| ≤ 1/(s.m:ℝ)^100/2 → y ∈ C.carrier := by
  let δ (m : ℕ) := 2/(m:ℝ)^100
  let β := 1/(s.m:ℝ)^100
  have hb0 : 0 < (s.b:ℝ) := Nat.cast_pos.mpr s.b_pos
  have hm0 : 0 < (s.m:ℝ) := Nat.cast_pos.mpr s.m_pos
  have hβ : 0 < β := by unfold β; positivity
  have ht : Tendsto δ atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop ((tendsto_pow_atTop (by decide : 100 ≠ 0)).comp
      tendsto_natCast_atTop_atTop)
  have widths : ∀ᶠ m : ℕ in atTop, ∀ I ∈ s.L.intervals, 2*δ m < I.2-I.1 := by
    refine (eventually_all_finite s.L.intervals.finite_toSet).mpr ?_
    intro I hi
    have hw := s.L.lt I hi
    filter_upwards [ht.eventually (gt_mem_nhds (show 0 < (I.2-I.1)/2 by linarith only [hw]))]
      with m h
    linarith only [h]
  have hl (I) (hi : I ∈ s.L.intervals) : 1/(s.b:ℝ) ≤ I.1 :=
    (s.regL.subset (s.L.interval_subset hi ⟨le_rfl,(s.L.lt I hi).le⟩)).1
  filter_upwards [widths,ht.eventually (ge_mem_nhds (show 0 < β/4 by positivity)),
    eventually_ge_atTop s.m,
    tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (4*(s.L.card:ℝ)*s.b))]
    with m hw hδ hm hsize b hb
  have hm1 : 1 ≤ (m:ℝ) := by exact_mod_cast s.m_pos.trans_le hm
  have hδ0 : 0 < δ m := by
    have : 0 < (m:ℝ) := zero_lt_one.trans_le hm1
    unfold δ
    positivity
  obtain ⟨C,sub,deep,loss,safe⟩ := trim s.L hδ0 hb0 hl hw
  refine ⟨C,⟨?_,s.regL.card_le.trans (Nat.pow_le_pow_left hm _),
    s.regL.fundamental,sub,?_,?_⟩,?_⟩
  · intro x hx
    have h := s.regL.subset hx
    have hbb : (s.b:ℝ) ≤ b := by exact_mod_cast hb
    exact ⟨(one_div_le_one_div_of_le hb0 hbb).trans h.1,h.2.trans hbb⟩
  · intro x hx y hy
    apply deep x hx y
    rw [show δ m / 2 = 1/(m:ℝ)^100 by unfold δ; ring]
    exact hy
  · rw [s.regL.fundamental.length] at loss
    exact (sub_le_sub_left (enough hm1 hsize) _).trans loss
  · intro x hx y hy
    apply safe
    intro z hz
    apply s.regL.buffer x hx z
    rw [show z-x = (z-y)+(y-x) by ring]
    refine (abs_add_le _ _).trans ?_
    change δ m ≤ β/4 at hδ
    change |y-x| ≤ β/2 at hy
    change _ ≤ β
    linarith only [hz,hδ,hy]

end FieldTarget.AxisInterior

#print axioms FieldTarget.AxisInterior.restore
