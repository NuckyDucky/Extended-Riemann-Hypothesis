import GreenGridTraffic

/-! A witness at a prescribed deficit, on any chosen grid. -/
noncomputable section
namespace GreenGrid
open Finset GreenMix GreenWaveCell FieldTarget GreenTower GreenFixedCharge
open GreenFixedMotion Real Filter ArtinPrimitiveRootsConjecture
open scoped Classical

variable {F : Type} [Field F] [NumberField F] [IsGalois ℚ F]

def toll (F : Type) [Field F] [NumberField F] (u : ℝ) :=
  6 * rate F / exp (u/2)

def Band (S : Finset (Over F)) (ε δ u Y : ℝ) (r : ℕ → ℕ) : Prop :=
  ∀ U, Full (u+1) (stop δ u) U → (∀ i ∈ U, r (i+1) ≠ r i) →
    |deficit F δ u U - Y| ≤ toll F u → ∃ E ∈ S, ε * Y ≤ extra E δ u U

theorem toll_bound (L : Type) [Field L] [NumberField L] {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ u : ℝ in atTop, toll L u ≤ ε := by
  filter_upwards [eventually_ge_atTop (12 * rate L / ε)] with u hu
  rw [toll,div_le_iff₀ (exp_pos _)]
  linarith only [(div_le_iff₀ he).mp hu,mul_le_mul_of_nonneg_left (add_one_le_exp (u/2)) he.le,he]

omit [IsGalois ℚ F] in
theorem scaled (E : Over F) {δ u p : ℝ} {T U : Finset ℕ}
    (hd : 0 < δ) (hu : 2 ≤ u) (ht : Full (u+1) (stop δ u) T)
    (hv : Full (u+1) (stop δ u) U)
    (hp : ∀ n, 0 ≤ p * count T n - count U n ∧ p * count T n - count U n ≤ 2) :
    |p * deficit E.M δ u T - deficit E.M δ u U| ≤ toll E.M u := by
  have h := estimate E (by linarith : 0 ≤ u+1)
    (by unfold stop; nlinarith : u+1 ≤ stop δ u) ht hv hp
  rw [transpose E hu ht,transpose E hu hv] at h
  exact h.trans (div_le_div_of_nonneg_left (mul_nonneg (by norm_num) (rate_pos E.M).le)
    (exp_pos _) (GreenWordInterior.root_lower (by linarith : 0 ≤ u)))

theorem narrow (S : Finset (Over F)) {δ u X Y ε η : ℝ} {T : Finset ℕ}
    (hd : 0 < δ) (hu : 2 ≤ u) (ht : Full (u+1) (stop δ u) T)
    (hx : 0 < X) (hb : deficit F δ u T = X) (hy : 1 ≤ Y)
    (hs : ∀ E ∈ S, extra E δ u T < η * X) (hη : η ≤ ε / 2)
    (hc : toll F u ≤ ε/4) (he : ∀ E ∈ S, toll E.M u ≤ ε/4)
    {m : ℕ} {r : ℕ → ℕ} (hr : Grid m r) (hm : Y*m ≤ X) :
    ¬ Band S ε δ u Y r := by
  have ht' : T.Nonempty := by
    by_contra! emp
    have h0 : total (base F) (u+1) (stop δ u) T = deficit F δ u T :=
      transpose (base F) hu ht
    rw [hb,emp,total,sum_empty] at h0
    exact hx.ne h0
  have hε : 0 < ε := by
    have hh : 0 < toll F u := div_pos (by linarith [rate_pos F]) (exp_pos _)
    linarith only [hc,hh]
  let p := Y/X
  have hp : 0 < p := div_pos (by linarith) hx
  have hpx : p*X = Y := div_mul_cancel₀ _ hx.ne'
  have hpm : p*m ≤ 1 := by
    rw [show p*m = Y*m/X by unfold p; ring,div_le_iff₀ hx,one_mul]
    exact hm
  obtain ⟨U,hU,hrU,hsU⟩ := thin hr hp.le hpm (by linarith : 0 < u+1) ht ht'
  have hF : |p * deficit F δ u T - deficit F δ u U| ≤ toll F u :=
    scaled (base F) hd hu ht hU hsU
  rw [hb,hpx,abs_sub_comm] at hF
  intro band
  obtain ⟨E,hE,hg⟩ := band U hU hrU hF
  have hE' := abs_le.mp ((scaled E hd hu ht hU hsU).trans (he E hE))
  have hs' := mul_lt_mul_of_pos_left (hs E hE) hp
  rw [mul_left_comm p η,hpx] at hs'
  have hX : p * deficit F δ u T = Y := by rw [hb,hpx]
  have hh := (abs_le.mp (hF.trans hc)).2
  have hη' := mul_le_mul_of_nonneg_right hη (by linarith : 0 ≤ Y)
  have hε' := mul_le_mul_of_nonneg_left hy hε.le
  unfold extra at hs' hg
  unfold deficit at hE' hX hh
  linarith only [hE'.2,hs',hg,hX,hh,hη',hε']

set_option maxHeartbeats 600000 in
theorem failure {Z : ℂ → ℂ} (hZ : IsDedekindZeta F Z) {w : ℂ}
    (hw : 1/2 < w.re) (h1 : w.re < 1) (hz : Z w = 0)
    (S : Finset (Over F)) (hs : ∀ E ∈ S, Relative E) {D ε k : ℝ}
    (he : 0 < ε) (hd : 0 < D) (hk : 0 < k) (hkr : k < (1+D/2)*(w.re-1/2)) :
    ∀ᶠ u : ℝ in atTop, ∀ δ ≥ D, ∀ Y : ℝ, 1 ≤ Y → ∀ m : ℕ, Y*m ≤ exp (k*u) →
      ∀ r, Grid m r → ¬ Band S ε δ u Y r := by
  let J := insert (base F) S
  let η := min 1 (ε/2)
  have hη : 0 < η := by unfold η; positivity
  have hη' : η ≤ 1 := min_le_left _ _
  have hb : base F ∈ J := mem_insert_self _ _
  have hj : ∀ E ∈ J, Relative E := by
    intro E hE
    rcases mem_insert.mp hE with rfl|hE
    · exact relative_id F
    · exact hs E hE
  have hh := ratio_cells hZ hw h1 hz J hb hj (show 1-η < 1 by linarith)
    (by linarith : 1 < 1+D/2) hk hkr
  have shift : Tendsto (fun u : ℝ => u+1) atTop atTop :=
    tendsto_atTop_mono (fun u => le_add_of_nonneg_right zero_le_one) tendsto_id
  have small : ∀ᶠ u : ℝ in atTop, ∀ E ∈ J, toll E.M u ≤ ε/4 :=
    (eventually_all_finset J).mpr fun E _ => toll_bound E.M (by positivity)
  filter_upwards [shift.eventually hh,small,eventually_ge_atTop (2:ℝ)] with u hu hc hu2
  obtain ⟨T,hT,ht⟩ := hu
  intro δ hδ Y hy m hm r hr
  obtain ⟨hf,heq⟩ := hT.widen (K := F)
    (by unfold stop; nlinarith : (1+D/2)*(u+1) ≤ stop δ u)
  have big (E) (hE : E ∈ J) :
      exp (k*u) < deficit E.M δ u T - (1-η)*deficit F δ u T := by
    have eq (A : Over F) : deficit A.M δ u T = total A (u+1) ((1+D/2)*(u+1)) T :=
      (transpose A hu2 hf).symm.trans (heq A)
    rw [eq E,show deficit F δ u T = _ from eq (base F)]
    have he' := exp_le_exp.mpr (show k*u ≤ k*(u+1) by linarith)
    linarith only [he',exp_pos (k*u),ht E hE]
  have hbase : exp (k*u) < η * deficit F δ u T := by
    have hx : exp (k*u) < deficit F δ u T - (1-η)*deficit F δ u T := big (base F) hb
    linarith only [hx]
  have hpos := pos_of_mul_pos_right ((exp_pos _).trans hbase) hη.le
  refine narrow (F := F) S (X := deficit F δ u T) (η := η) (hd.trans_le hδ) hu2 hf hpos rfl hy (fun E hE => ?_)
    (min_le_right _ _) (hc (base F) hb) (fun E hE => hc E (mem_insert_of_mem hE)) hr
    (hm.trans (hbase.le.trans (mul_le_of_le_one_left hpos.le hη')))
  have h := big E (mem_insert_of_mem hE)
  unfold extra
  unfold deficit at h ⊢
  linarith only [h,exp_pos (k*u)]

#print axioms toll_bound
#print axioms scaled
#print axioms narrow
#print axioms failure
end GreenGrid
