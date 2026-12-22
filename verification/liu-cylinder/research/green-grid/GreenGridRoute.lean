import GreenGridBand

/-! The reduction in both directions. No pole or quotient is used in either
finite comparison. Only the forward zero bound uses the analytic comparison. -/
noncomputable section
namespace GreenGrid
open Finset GreenMix GreenWaveCell FieldTarget GreenTower GreenFixedCharge
open GreenFixedMotion Real Filter ArtinPrimitiveRootsConjecture
open scoped Classical

variable {F : Type} [Field F] [NumberField F] [IsGalois ℚ F]

theorem recover {S : Finset (Over F)} {δ u Y ε : ℝ} {m : ℕ} {r : ℕ → ℕ}
    (hd : 0 < δ) (hu : 2 ≤ u) (hy : 1 ≤ Y) (hr : Grid m r)
    (hc : toll F u ≤ ε/4) (he : ∀ E ∈ S, toll E.M u ≤ ε/4)
    (h : Band S ε δ u Y r) (T : Finset ℕ) (ht : Full (u+1) (stop δ u) T)
    (hx : Y*m ≤ deficit F δ u T) :
    ∃ E ∈ S, ε/2 * deficit F δ u T ≤ extra E δ u T := by
  have hm : 0 < m := by have := hr.lag 0; have := hr.left 0; omega
  have hp : 0 < deficit F δ u T := lt_of_lt_of_le
    (mul_pos (zero_lt_one.trans_le hy) (Nat.cast_pos.mpr hm)) hx
  by_contra! bad
  exact narrow S hd hu ht hp rfl hy bad le_rfl hc he hr hx h

omit [IsGalois ℚ F] in
theorem from_fraction {S : Finset (Over F)} {δ u η Y : ℝ} (hu : 0 ≤ u)
    (hη : 0 < η) (hη' : η ≤ 1) (hc : toll F u ≤ 1)
    (hy : 4 * exp (u/2) ≤ η * Y) (h : Fraction S η δ u) (r : ℕ → ℕ) :
    Band S (η/2) δ u Y r := by
  intro T ht _ hb
  have h1 := (abs_le.mp (hb.trans hc)).1
  have h2 := one_le_exp (show 0 ≤ u/2 by linarith)
  have hh := mul_le_mul_of_nonneg_left h1 hη.le
  obtain ⟨E,he,hg⟩ := h T ht (by linarith only [hy,h2,hh,hη'])
  exact ⟨E,he,by linarith only [hy,h2,hh,hη',hg]⟩

def Late (S : Finset (Over F)) (D ε k : ℝ) : Prop :=
  ∀ t : ℝ, ∃ u ≥ t, ∃ δ ≥ D, ∃ Y : ℝ, 1 ≤ Y ∧ ∃ m : ℕ, Y*m ≤ exp (k*u) ∧
    ∃ r, Grid m r ∧ Band S ε δ u Y r

def Search (F : Type) [Field F] [NumberField F] : Prop :=
  ∀ D : ℝ, 0 < D → ∃ S : Finset (Over F), S.Nonempty ∧ (∀ E ∈ S, Relative E) ∧
    ∃ ε : ℝ, 0 < ε ∧ Late S D ε 1

theorem ceiling {S : Finset (Over F)} (hs : ∀ E ∈ S, Relative E) {D ε k : ℝ}
    (hd : 0 < D) (he : 0 < ε) (hk : 0 < k) (p : Late S D ε k)
    {Z : ℂ → ℂ} (hZ : IsDedekindZeta F Z) {w : ℂ} (h1 : w.re < 1) (hz : Z w = 0) :
    w.re ≤ 1/2 + k/(1+D/2) := by
  by_contra! hl
  have hD : 0 < 1+D/2 := by positivity
  have hw : 1/2 < w.re := by linarith [div_pos hk hD]
  have hkr : k < (1+D/2)*(w.re-1/2) := by
    rw [mul_comm]
    exact (div_lt_iff₀ hD).mp (by linarith)
  obtain ⟨t,ht⟩ := eventually_atTop.mp (failure hZ hw h1 hz S hs he hd hk hkr)
  obtain ⟨u,hu,δ,hδ,Y,hy,m,hm,r,hr,h⟩ := p t
  exact ht u hu δ hδ Y hy m hm r hr h

theorem grid_rh (p : Search F) : DedekindZetaRH F := by
  by_contra bad
  obtain ⟨Z,hZ,w,hw,h1,hz⟩ := GreenTower.right bad
  have ha : 0 < w.re-1/2 := by linarith
  let D := 2/(w.re-1/2)
  have hd : 0 < D := by unfold D; positivity
  obtain ⟨S,_,hs,ε,he,h⟩ := p D hd
  have hbound := ceiling hs hd he one_pos h hZ h1 hz
  have hh : 1 < (w.re-1/2)*(1+D/2) := by
    have he : D*(w.re-1/2) = 2 := div_mul_cancel₀ _ ha.ne'
    linarith only [he,ha]
  have he' := (div_lt_iff₀ (show 0 < 1+D/2 by positivity)).mpr hh
  linarith

theorem grid_erh
    (p : ∀ (L : Type) [Field L] [NumberField L] [IsGalois ℚ L],
      (∃ ζ : L, IsPrimitiveRoot ζ 12) → (Discriminant23GaloisField →ₐ[ℚ] L) → Search L)
    (M : Type*) [Field M] [NumberField M] : DedekindZetaRH M :=
  allRH_of_twelfth_root_sextic_overfield_RH
    (fun L _ _ _ hz hi => grid_rh (p L hz hi)) M

omit [IsGalois ℚ F] in
theorem transfer (p : ByWidth (Fraction (F := F))) : Search F := by
  intro D hd
  obtain ⟨S,hn,hs,η,hη,hη',hp⟩ := p D hd
  refine ⟨S,hn,hs,η/2,half_pos hη,fun t => ?_⟩
  obtain ⟨v,hv⟩ := eventually_atTop.mp (toll_bound F (ε := 1) one_pos)
  obtain ⟨u,hu,δ,hδ,h⟩ := hp (max t (max v (16/η)))
  obtain ⟨ht,hu⟩ := max_le_iff.mp hu
  obtain ⟨hv',hu⟩ := max_le_iff.mp hu
  have hu0 : 0 ≤ u := le_trans (by positivity) hu
  have hlarge : 4/η ≤ exp (u/4) := by
    rw [show (4:ℝ)/η = (16/η)/4 by ring]
    linarith only [hu,add_one_le_exp (u/4)]
  let Y := (4/η) * exp (u/2)
  let m := ⌊exp (u/4)⌋₊
  have hy : 1 ≤ Y := one_le_mul_of_one_le_of_one_le
    ((le_div_iff₀ hη).mpr (by linarith)) (one_le_exp (by linarith))
  have hm : 0 < m := Nat.le_floor (by simpa using one_le_exp (show 0 ≤ u/4 by linarith))
  have hb : Y*m ≤ exp (1*u) := by
    calc
      _ ≤ (exp (u/4) * exp (u/2)) * exp (u/4) :=
        mul_le_mul (mul_le_mul_of_nonneg_right hlarge (exp_pos _).le)
          (Nat.floor_le (exp_pos _).le) (Nat.cast_nonneg _) (by positivity)
      _ = _ := by rw [← exp_add,← exp_add]; ring_nf
  refine ⟨u,ht,δ,hδ,Y,hy,m,hb,tick m 0,ticks hm,
    from_fraction hu0 hη hη' (hv u hv') ?_ h _⟩
  unfold Y
  exact le_of_eq (by field_simp)

theorem grid_iff : Search F ↔ DedekindZetaRH F :=
  ⟨grid_rh,fun h => transfer (fraction_iff.mpr h)⟩

#print axioms recover
#print axioms from_fraction
#print axioms ceiling
#print axioms grid_rh
#print axioms grid_erh
#print axioms transfer
#print axioms grid_iff
end GreenGrid
