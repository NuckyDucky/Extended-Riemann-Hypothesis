import GreenMixHistory

/-! Three ways to pay a late window on a fixed finite family of overfields. -/
noncomputable section
namespace GreenMix
open ArtinPrimitiveRootsConjecture FieldTarget GreenTower GreenWaveCell GreenFieldEnergy
open GreenFixedCharge GreenTowerMask Finset Real Filter

variable {K : Type*} [Field K] [NumberField K]

def Cofinal (P : Finset (Over K) → ℝ → ℝ → Prop) : Prop :=
  ∀ D : ℝ, 0 < D → ∃ S : Finset (Over K), S.Nonempty ∧
    ∀ t : ℝ, ∃ u ≥ t, ∃ δ ≥ D, P S δ u

def Mixed (S : Finset (Over K)) (δ u : ℝ) : Prop :=
  ∃ l : Over K → ℝ, (∀ E ∈ S, 0 ≤ l E) ∧ (∑ E ∈ S, l E) = 1 ∧
    pos (fun i => ∑ E ∈ S, l E * centeredSplitPrimeCellScore E.M i)
      (u+1) (stop δ u) ≤ exp (u/2)

def Selected (S : Finset (Over K)) (δ u : ℝ) : Prop :=
  ∀ T, Full (u+1) (stop δ u) T →
    ∃ E ∈ S, total E (u+1) (stop δ u) T ≤ exp (u/2)

def History (S : Finset (Over K)) (δ u : ℝ) : Prop :=
  ∀ T, Full (u+1) (stop δ u) T →
    ∃ E ∈ S, ∃ κ : ℝ, 0 < κ ∧ κ < 1/2 ∧ ∃ G, Valid E κ δ u T G ∧
      adaptive E.M δ u T G ≤ exp (u/2)

theorem weaken {P Q : Finset (Over K) → ℝ → ℝ → Prop}
    (h : ∀ S δ u, S.Nonempty → 2 ≤ u → P S δ u → Q S δ u)
    (hp : Cofinal P) : Cofinal Q := by
  intro D hd
  obtain ⟨S,hs,hw⟩ := hp D hd
  refine ⟨S,hs,fun t => ?_⟩
  obtain ⟨u,hu,δ,hδ,hp⟩ := hw (max t 2)
  exact ⟨u,(le_max_left _ _).trans hu,δ,hδ,h S δ u hs ((le_max_right _ _).trans hu) hp⟩

theorem select {S : Finset (Over K)} {δ u : ℝ} (hne : S.Nonempty) (hm : Mixed S δ u) :
    Selected S δ u := by
  classical
  obtain ⟨l,hl,hs,hb⟩ := hm
  rw [pos,cell_price] at hb
  let a := u+1
  let b := stop δ u
  let x := fun E : Over K => centeredSplitPrimeCellScore E.M
  have hh := (GreenMixDual.dual (s a b) S (h a b) x (exp (u/2)) hne
    (fun i _ => h_nonneg a b i)).mp ⟨l,hl,hs,by
      refine le_trans ?_ hb
      apply sum_le_sum
      intro i _
      rw [mul_max_of_nonneg _ _ (h_nonneg _ _ _),mul_zero]⟩
  intro T hT
  obtain ⟨E,hE,he⟩ := hh (fun i => if i ∈ T then h a b i else 0)
    (fun i _ => by split <;> simp [h_nonneg])
  refine ⟨E,hE,?_⟩
  have hf : (s a b).filter (fun i => i ∈ T) = T := by
    ext i
    exact mem_filter.trans ⟨And.right,fun hi => ⟨hT.1 hi,hi⟩⟩
  simp only [ite_mul,zero_mul,← sum_filter,hf] at he
  exact he

theorem with_history {S : Finset (Over K)} {δ u : ℝ} (hu : 2 ≤ u)
    (hp : Selected S δ u) : History S δ u := by
  intro T hT
  obtain ⟨E,hE,h⟩ := hp T hT
  exact ⟨E,hE,1/4,by norm_num,by norm_num,fun _ => id,fun _ _ _ _ => by simp,
    (identity E hu hT).trans_le h⟩

theorem mixed_selected (h : Cofinal (Mixed (K := K))) : Cofinal (Selected (K := K)) :=
  weaken (fun _ _ _ hn _ => select hn) h

theorem selected_history (h : Cofinal (Selected (K := K))) : Cofinal (History (K := K)) :=
  weaken (fun _ _ _ _ hu => with_history hu) h

theorem zero_bound {Z : ℂ → ℂ} (hZ : IsDedekindZeta K Z) {w : ℂ}
    (h1 : w.re < 1) (hz : Z w = 0) {D : ℝ} (hd : 0 < D)
    (S : Finset (Over K)) (hne : S.Nonempty)
    (p : ∀ t : ℝ, ∃ u ≥ t, ∃ δ ≥ D, History S δ u) :
    w.re ≤ 1/2 + (1/2)/(1+D/2) := by
  by_contra! hl
  have hD : 0 < 1+D/2 := by positivity
  have hw : 1/2 < w.re := by linarith [show 0 < (1/2)/(1+D/2) by positivity]
  have hkr : 1/2 < (1+D/2)*(w.re-1/2) := by
    rw [mul_comm]
    exact (div_lt_iff₀ hD).mp (by linarith)
  obtain ⟨t,ht⟩ := eventually_atTop.mp (persistent hZ hw h1 hz S hne hd (by norm_num) hkr)
  obtain ⟨u,hu,δ,hδ,hist⟩ := p t
  obtain ⟨T,hT⟩ := ht u hu
  obtain ⟨hf,hE⟩ := hT δ hδ
  obtain ⟨E,he,κ,_,hκ,G,hg,hb⟩ := hist T hf
  have ha := (hE E he).2 κ hκ hκ.le G hg
  rw [show 1/2*u = u/2 by ring] at ha
  linarith only [ha,hb,exp_pos (u/2)]

theorem descend (p : Cofinal (History (K := K))) : DedekindZetaRH K := by
  by_contra bad
  obtain ⟨Z,hZ,w,hw,h1,hz⟩ := GreenTower.right bad
  have ha : 0 < w.re-1/2 := by linarith
  let D := 1/(w.re-1/2)
  have hd : 0 < D := div_pos one_pos ha
  obtain ⟨S,hne,h⟩ := p D hd
  have hbound := zero_bound hZ h1 hz hd S hne h
  have hh : 1/2 < (w.re-1/2)*(1+D/2) := by
    have he : D*(w.re-1/2) = 1 := div_mul_cancel₀ _ ha.ne'
    nlinarith
  have he := (div_lt_iff₀ (show 0 < 1+D/2 by positivity)).mpr hh
  linarith

theorem reverse (F : Type) [Field F] [NumberField F] [IsGalois ℚ F]
    (hf : DedekindZetaRH F) : Cofinal (Mixed (K := F)) := by
  classical
  intro D hd
  let E : Over F := { M := F, emb := AlgHom.id ℚ F }
  have hw := (GreenFieldWindows.late_iff F).mpr hf (1/4) (D/2) (by norm_num) (half_pos hd)
  obtain ⟨t,ht⟩ := eventually_atTop.mp hw
  refine ⟨{E},singleton_nonempty _,fun r => ?_⟩
  let u := max r (max t 1)
  have hu : 1 ≤ u := (le_max_right _ _).trans (le_max_right _ _)
  have hx : t ≤ u := (le_max_left _ _).trans (le_max_right _ _)
  have hp := (GreenFieldPulse.test F _ _ (exp_pos _)).mpr (ht (u+1) (by linarith))
  refine ⟨u,le_max_left _ _,D,le_rfl,fun _ => 1,by simp,by simp,?_⟩
  simp only [sum_singleton,one_mul]
  exact hp.trans (exp_le_exp.mpr (by linarith))

theorem history_iff (F : Type) [Field F] [NumberField F] [IsGalois ℚ F] :
    Cofinal (History (K := F)) ↔ DedekindZetaRH F :=
  ⟨descend,fun hf => selected_history (mixed_selected (reverse F hf))⟩

theorem selected_iff (F : Type) [Field F] [NumberField F] [IsGalois ℚ F] :
    Cofinal (Selected (K := F)) ↔ DedekindZetaRH F :=
  ⟨fun p => descend (selected_history p),fun hf => mixed_selected (reverse F hf)⟩

theorem mixed_iff (F : Type) [Field F] [NumberField F] [IsGalois ℚ F] :
    Cofinal (Mixed (K := F)) ↔ DedekindZetaRH F :=
  ⟨fun p => descend (selected_history (mixed_selected p)),reverse F⟩

theorem all_fields
    (p : ∀ (F : Type) [Field F] [NumberField F] [IsGalois ℚ F],
      (∃ ζ : F, IsPrimitiveRoot ζ 12) → (Discriminant23GaloisField →ₐ[ℚ] F) →
      Cofinal (History (K := F)))
    (L : Type*) [Field L] [NumberField L] : DedekindZetaRH L :=
  allRH_of_twelfth_root_sextic_overfield_RH
    (fun F _ _ _ hz hi => descend (p F hz hi)) L

#print axioms select
#print axioms zero_bound
#print axioms descend
#print axioms reverse
#print axioms history_iff
#print axioms selected_iff
#print axioms mixed_iff
#print axioms all_fields
end GreenMix
