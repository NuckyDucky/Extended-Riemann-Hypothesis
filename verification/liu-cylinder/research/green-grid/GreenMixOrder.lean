import GreenMixField
import GreenMixAdd
import Batteries.Tactic.OpenPrivate
import DedekindCenteredPrimeArea

noncomputable section
namespace GreenMix
open ArtinPrimitiveRootsConjecture FieldTarget DyadicPrimeWindow GreenTower Filter Finset
open scoped Topology Classical
open private FieldTarget.exists_entire_riemannZeta_sub_pole
  FieldTarget.centeredPrime_poleData FieldTarget.fieldCoeff FieldTarget.fieldCoeff_le
  from DedekindCenteredPrimeArea


/-! Retain the actual order at every shifted pole to compare an overfield
with a fixed fraction of its base signal. -/
open NumberField Complex

variable (F : Type) [Field F] [NumberField F]

def poles (R : ℂ → ℂ) := {z : ℂ | 0 < z.re ∧ R (z + ((1/2:ℝ):ℂ)) = 0}

def ord (R : ℂ → ℂ) (z : ℂ) : ℝ := analyticOrderNatAt R (z + ((1/2:ℝ):ℂ))

structure Exact (Z R Φ : ℂ → ℂ) : Prop where
  zeta : IsDedekindZeta F Z
  entire : Differentiable ℂ R
  eqn : ∀ w ≠ 1, R w = (w-1)*Z w
  unit : R 1 ≠ 0
  finite : ∀ w, analyticOrderAt R w ≠ ⊤
  data : Deduction.PoleData (logWindow (centeredDedekindPrimeScore F) (1/2)) Φ (poles R)
  res : ∀ z ∈ poles R, 0 < ord R z ∧ Part Φ z ((ord R z:ℂ)*phase z)

theorem exact_order : ∃ Z R Φ : ℂ → ℂ, Exact F Z R Φ := by
  obtain ⟨W,hW,_⟩ := exists_dedekind_continuation_with_reflection F
  obtain ⟨R,hRd,hR⟩ := exists_entire_dedekind_regularization hW
  obtain ⟨A,hAd,hAe⟩ := FieldTarget.exists_entire_riemannZeta_sub_pole
  have hp := FieldTarget.centeredPrime_poleData F hW hRd hR hAd hAe
  have hOne : R 1 ≠ 0 := by
    suffices R 1 = (dedekindZeta_residue F : ℂ) by
      rw [this]
      exact_mod_cast dedekindZeta_residue_ne_zero F
    have hIn : Tendsto (fun x : ℝ ↦ (x : ℂ)) (𝓝[>] 1) (𝓝 (1 : ℂ)) := by
      simpa only [ofReal_one] using
        (continuous_ofReal.continuousAt (x := (1 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds
    have hLim := (hRd 1).continuousAt.tendsto.comp hIn
    apply tendsto_nhds_unique hLim
    apply (tendsto_sub_one_mul_dedekindZeta_nhdsGT F).congr'
    filter_upwards [self_mem_nhdsWithin] with x hx
    have hxre : 1 < (x : ℂ).re := by simpa using hx
    have hx1 : (x : ℂ) ≠ 1 := by rintro h; rw [h] at hxre; norm_num at hxre
    change _ = R (x : ℂ)
    rw [hR _ hx1, hW.2 _ hxre]
  have fin (w : ℂ) : analyticOrderAt R w ≠ ⊤ := by
    have hAn : AnalyticOnNhd ℂ R Set.univ := fun s _ => hRd.analyticAt s
    refine hAn.analyticOrderAt_ne_top_of_isPreconnected isPreconnected_univ
      (Set.mem_univ (1:ℂ)) (Set.mem_univ _) ?_
    exact fun ht => hOne (analyticOrderAt_eq_top.mp ht).self_of_nhds
  refine ⟨W,R,_,hW,hRd,hR,hOne,fin,hp,?_⟩
  intro z hz
  have hr : R (z + ((1/2:ℝ):ℂ)) = 0 := hz.2
  have hz0 : 0 < z.re := hz.1
  have hfinite := fin (z + ((1/2:ℝ):ℂ))
  unfold ord
  have hAZ : AnalyticOnNhd ℂ A {s : ℂ | 1/2 < s.re} := fun s _ => hAd.analyticAt s
  have hQ := (hAZ.add (RationalPrimePowers.correction_analyticOnNhd
    (Nat.cast_nonneg _) (FieldTarget.fieldCoeff_le F))).neg
  have hin : 1/2 < (z + ((1/2:ℝ):ℂ)).re := by
    simp only [Complex.add_re,Complex.ofReal_re]; linarith
  obtain ⟨hne,_,H,hH,hEq⟩ := correctedTransform_shift_principal_part
    (z := z) (a := 1/2) (by linarith : 0 < (z + ((1/2:ℝ):ℂ)).re)
    (hRd.analyticAt _) hr hfinite (hQ _ hin)
  have hn : analyticOrderNatAt R (z + ((1/2:ℝ):ℂ)) ≠ 0 := by
    intro h
    exact hne (by rw [h,Nat.cast_zero,zero_mul])
  refine ⟨
    Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn),H,hH,?_⟩
  filter_upwards [hEq] with s hs
  simpa only [phase,Complex.ofReal_natCast] using hs


theorem order_le {R Q g : ℂ → ℂ} {w : ℂ} (hr : AnalyticAt ℂ R w)
    (hg : AnalyticAt ℂ g w) (hr' : analyticOrderAt R w ≠ ⊤)
    (hq' : analyticOrderAt Q w ≠ ⊤) (he : Q =ᶠ[𝓝 w] g * R) :
    analyticOrderNatAt R w ≤ analyticOrderNatAt Q w := by
  have h : analyticOrderAt R w ≤ analyticOrderAt Q w := by
    rw [analyticOrderAt_congr he,analyticOrderAt_mul hg hr]
    exact le_add_self
  rw [← Nat.cast_analyticOrderNatAt hr',← Nat.cast_analyticOrderNatAt hq'] at h
  exact_mod_cast h

#print axioms exact_order
#print axioms order_le
end GreenMix
