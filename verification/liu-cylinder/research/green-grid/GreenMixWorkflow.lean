import GreenMixFraction

/-! Forward implications consume arithmetic bounds directly.
The converses are recorded separately to make dependence on RH explicit. -/
noncomputable section
namespace GreenMix
open ArtinPrimitiveRootsConjecture FieldTarget GreenTower GreenWaveCell GreenFieldEnergy
open GreenFixedCharge GreenFixedCoverage GreenTowerMask Finset Real Filter
open scoped Classical

variable {F : Type} [Field F] [NumberField F] [IsGalois ℚ F]

def ByWidth (P : Finset (Over F) → ℝ → ℝ → ℝ → Prop) : Prop :=
  ∀ D : ℝ, 0 < D → ∃ S : Finset (Over F), S.Nonempty ∧ (∀ E ∈ S, Relative E) ∧
    ∃ η : ℝ, 0 < η ∧ η ≤ 1 ∧ ∀ t : ℝ, ∃ u ≥ t, ∃ δ ≥ D, P S η δ u

omit [IsGalois ℚ F] in
theorem follow (h : ByWidth (Fraction (F := F))) : ByWidth (Follow (F := F)) := by
  intro D hd
  obtain ⟨S,hn,hs,η,hη,hη',hp⟩ := h D hd
  refine ⟨S,hn,hs,η,hη,hη',fun t => ?_⟩
  obtain ⟨u,hu,δ,hδ,hp⟩ := hp (max t 2)
  exact ⟨u,(le_max_left _ _).trans hu,δ,hδ,follow_of_fraction ((le_max_right _ _).trans hu) hp⟩

theorem fraction_bound {Z : ℂ → ℂ} (hZ : IsDedekindZeta F Z) {w : ℂ}
    (h1 : w.re < 1) (hz : Z w = 0) {D : ℝ} (hd : 0 < D)
    (S : Finset (Over F)) (hs : ∀ E ∈ S, Relative E) {η : ℝ} (hη : 0 < η)
    (p : ∀ t : ℝ, ∃ u ≥ t, ∃ δ ≥ D, Follow S η δ u) :
    w.re ≤ 1/2 + (1/2)/(1+D/2) := by
  by_contra! hl
  have hD : 0 < 1+D/2 := by positivity
  have hw : 1/2 < w.re := by linarith [show 0 < (1/2)/(1+D/2) by positivity]
  have hkr : 1/2 < (1+D/2)*(w.re-1/2) := by
    rw [mul_comm]
    exact (div_lt_iff₀ hD).mp (by linarith)
  obtain ⟨t,ht⟩ := eventually_atTop.mp (fraction_failure hZ hw h1 hz S hs hη hd hkr)
  obtain ⟨u,hu,δ,hδ,hist⟩ := p t
  obtain ⟨T,hT⟩ := ht u hu
  obtain ⟨hf,hb,hE⟩ := hT δ hδ
  obtain ⟨E,he,κ,_,hκ,G,hg,hb'⟩ := hist T hf (by linarith only [hb,exp_pos (u/2)])
  have ha := (hE E he).2 κ hκ G hg
  linarith only [ha,hb',exp_pos (u/2)]

theorem follow_rh (p : ByWidth (Follow (F := F))) : DedekindZetaRH F := by
  by_contra bad
  obtain ⟨Z,hZ,w,hw,h1,hz⟩ := GreenTower.right bad
  have ha : 0 < w.re-1/2 := by linarith
  let D := 1/(w.re-1/2)
  have hd : 0 < D := div_pos one_pos ha
  obtain ⟨S,_,hs,η,hη,_,h⟩ := p D hd
  have hbound := fraction_bound hZ h1 hz hd S hs hη h
  have hh : 1/2 < (w.re-1/2)*(1+D/2) := by
    have he : D*(w.re-1/2) = 1 := div_mul_cancel₀ _ ha.ne'
    nlinarith
  have he := (div_lt_iff₀ (show 0 < 1+D/2 by positivity)).mpr hh
  linarith

theorem fraction_rh (p : ByWidth (Fraction (F := F))) : DedekindZetaRH F :=
  follow_rh (follow p)

theorem fraction_iff : ByWidth (Fraction (F := F)) ↔ DedekindZetaRH F := by
  refine ⟨fraction_rh,fun h D hd => ?_⟩
  refine ⟨{base F},singleton_nonempty _,by simpa [base] using relative_id F,
    1,one_pos,le_rfl,fun t => ?_⟩
  have hw := (GreenFieldWindows.late_iff F).mpr h (1/4) (D/2) (by norm_num) (half_pos hd)
  obtain ⟨r,hr⟩ := eventually_atTop.mp hw
  let u := max t (max r 2)
  have hu : 2 ≤ u := (le_max_right _ _).trans (le_max_right _ _)
  have hx : r ≤ u := (le_max_left _ _).trans (le_max_right _ _)
  have hp := (GreenFieldPulse.test F _ _ (exp_pos _)).mpr (hr (u+1) (by linarith))
  have hm : Mixed {base F} D u := by
    refine ⟨fun _ => 1,by simp,by simp,?_⟩
    simp only [sum_singleton,one_mul,base]
    exact hp.trans (exp_le_exp.mpr (by linarith))
  have hsu := (supply_eq hu).mpr (select (singleton_nonempty _) hm)
  refine ⟨u,le_max_left _ _,D,le_rfl,fun T hf ht => ?_⟩
  obtain ⟨E,he,hE⟩ := hsu T hf
  rw [mem_singleton] at he
  subst E
  simp only [base] at hE
  unfold deficit at ht
  exact False.elim (by linarith only [ht,hE])

theorem review_erh
    (p : ∀ (L : Type) [Field L] [NumberField L] [IsGalois ℚ L],
      (∃ ζ : L, IsPrimitiveRoot ζ 12) → (Discriminant23GaloisField →ₐ[ℚ] L) →
      Cofinal (Mixed (K := L)))
    (M : Type*) [Field M] [NumberField M] : DedekindZetaRH M :=
  all_fields (fun L _ _ _ hz hi => selected_history (mixed_selected (p L hz hi))) M

theorem fractional_erh
    (p : ∀ (L : Type) [Field L] [NumberField L] [IsGalois ℚ L],
      (∃ ζ : L, IsPrimitiveRoot ζ 12) → (Discriminant23GaloisField →ₐ[ℚ] L) →
      ByWidth (Fraction (F := L)))
    (M : Type*) [Field M] [NumberField M] : DedekindZetaRH M :=
  allRH_of_twelfth_root_sextic_overfield_RH
    (fun L _ _ _ hz hi => fraction_rh (p L hz hi)) M

#print axioms follow
#print axioms fraction_bound
#print axioms follow_rh
#print axioms fraction_rh
#print axioms fraction_iff
#print axioms review_erh
#print axioms fractional_erh
end GreenMix
