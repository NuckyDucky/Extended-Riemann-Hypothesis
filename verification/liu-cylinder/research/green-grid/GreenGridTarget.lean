import GreenGridRelative

/-! A concrete single-residue criterion and the exact saving required from
an estimate centered at the usual splitting density. -/
noncomputable section
namespace GreenGrid
open GreenMix GreenMix.Liu GreenFixedCoverage GreenFixedCharge Finset FieldTarget
open GreenTower Filter Real ArtinPrimitiveRootsConjecture GreenFieldEnergy GreenWaveCell
open scoped Classical

variable {F : Type} [Field F] [NumberField F] [IsGalois ℚ F]

def stride (u : ℝ) := ⌊exp (u/2)⌋₊

def OnResidue (S : Finset (Over F)) (ε D u : ℝ) (j : ℕ) : Prop :=
  ∀ T, Full (u+1) (stop D u) T → (∀ i ∈ T, i % stride u = j) →
    |deficit F D u T - exp (u/2)| ≤ toll F u →
    ∃ E ∈ S, let M := top D u
             let w := W D u T
             deg E.M * missedIn E M w + ε*exp (u/2) ≤ (deg E.M - deg F)*observed F M w

def Windows (S : Finset (Over F)) (ε D : ℝ) : Prop :=
  ∀ t : ℝ, ∃ u ≥ t, ∃ j < stride u, OnResidue S ε D u j

def Request (F : Type) [Field F] [NumberField F] : Prop :=
  ∀ D : ℝ, 0 < D → ∃ S : Finset (Over F), (∀ E ∈ S, Relative E) ∧
    ∃ ε : ℝ, 0 < ε ∧ Windows S ε D

theorem supported {S : Finset (Over F)} {D ε : ℝ} (p : Windows S ε D) :
    Late S D ε 1 := by
  intro t
  obtain ⟨v,hv⟩ := eventually_atTop.mp (relative_test S)
  obtain ⟨u,hu,j,hj,h⟩ := p (max t (max v 0))
  obtain ⟨ht,hu⟩ := max_le_iff.mp hu
  obtain ⟨hv',hu⟩ := max_le_iff.mp hu
  have hb : exp (u/2) * (stride u:ℝ) ≤ exp (1*u) := by
    refine (mul_le_mul_of_nonneg_left (Nat.floor_le (exp_pos _).le) (exp_pos _).le).trans_eq ?_
    rw [← exp_add,add_halves,one_mul]
  refine ⟨u,ht,D,le_rfl,exp (u/2),one_le_exp (by linarith),stride u,hb,
    tick (stride u) j,ticks hj,(hv u hv' _ _ _ _).mpr ?_⟩
  intro T hf hg hx
  refine h T hf (fun i hi => ?_) hx
  by_contra hn
  exact hg i hi (by simp only [tick,ite_eq_right hn])

theorem request_rh (p : Request F) : DedekindZetaRH F := by
  by_contra bad
  obtain ⟨Z,hZ,w,hw,h1,hz⟩ := GreenTower.right bad
  have ha : 0 < w.re-1/2 := by linarith
  let D := 2/(w.re-1/2)
  have hd : 0 < D := by unfold D; positivity
  obtain ⟨S,hs,ε,he,h⟩ := p D hd
  have hbound := ceiling hs hd he one_pos (supported h) hZ h1 hz
  have hh : 1 < (w.re-1/2)*(1+D/2) := by
    have he : D*(w.re-1/2) = 2 := div_mul_cancel₀ _ ha.ne'
    linarith only [he,ha]
  have he' := (div_lt_iff₀ (show 0 < 1+D/2 by positivity)).mpr hh
  linarith

theorem single_residue_erh
    (p : ∀ (L : Type) [Field L] [NumberField L] [IsGalois ℚ L],
      (∃ ζ : L, IsPrimitiveRoot ζ 12) → (Discriminant23GaloisField →ₐ[ℚ] L) → Request L)
    (M : Type*) [Field M] [NumberField M] : DedekindZetaRH M :=
  allRH_of_twelfth_root_sextic_overfield_RH
    (fun L _ _ _ hz hi => request_rh (p L hz hi)) M

theorem below (h : DedekindZetaRH F) {D : ℝ} (hd : 0 < D) :
    ∀ᶠ u : ℝ in atTop, ∀ T, Full (u+1) (stop D u) T →
      deficit F D u T < exp (u/2) - toll F u := by
  obtain ⟨v,hv⟩ := eventually_atTop.mp ((GreenFieldWindows.late_iff F).mpr h
    (1/4) (D/2) (by norm_num) (half_pos hd))
  filter_upwards [eventually_ge_atTop v,eventually_ge_atTop (10:ℝ),
    toll_bound F (ε := 1) one_pos] with u hu hu' hc
  intro T ht
  have hp := (GreenFieldPulse.test F _ _ (exp_pos _)).mpr (hv (u+1) (by linarith))
  have hl : deficit F D u T ≤ exp (1/4*(u+1)) := by
    have eq : deficit F D u T = total (base F) (u+1) (stop D u) T :=
      (transpose (base F) (by linarith) ht).symm
    rw [eq]
    rw [pos,cell_price] at hp
    refine le_trans ?_ hp
    refine le_trans (sum_le_sum fun i _ => le_max_left _ (0:ℝ)) ?_
    exact sum_le_sum_of_subset_of_nonneg ht.1 fun _ _ _ => le_max_right _ _
  have he : 2 < exp (u/2-1/4*(u+1)) := by linarith [add_one_le_exp (u/2-1/4*(u+1))]
  have hh := mul_lt_mul_of_pos_right he (exp_pos (1/4*(u+1)))
  rw [← exp_add,sub_add_cancel] at hh
  have hn : 1 ≤ exp (1/4*(u+1)) := one_le_exp (by linarith)
  linarith only [hl,hc,hh,hn]

theorem fixed_iff (S : Finset (Over F)) (hs : ∀ E ∈ S, Relative E) {ε : ℝ} (he : 0 < ε) :
    (∀ D : ℝ, 0 < D → Windows S ε D) ↔ DedekindZetaRH F := by
  refine ⟨fun p => request_rh fun D hd => ⟨S,hs,ε,he,p D hd⟩,fun h D hd t => ?_⟩
  obtain ⟨u,hu,ht,hp⟩ := ((below h hd).and
    ((eventually_ge_atTop t).and (eventually_ge_atTop (0:ℝ)))).exists
  have hm : 0 < stride u := Nat.le_floor (by simpa using one_le_exp (show 0 ≤ u/2 by linarith))
  refine ⟨u,ht,0,hm,fun T hf _ hx => ?_⟩
  exact False.elim (by linarith only [hu T hf,(abs_le.mp hx).1])

omit [IsGalois ℚ F] in
theorem required_saving (E : Over F) (M : ℕ) (w : ℕ → ℝ) {A X g : ℝ}
    (ha : X = A - deg F * observed F M w) :
    g ≤ balance E M w ↔
      deg F * (deg E.M * missedIn E M w) + (deg E.M - deg F)*X + deg F*g ≤
        (deg E.M - deg F)*A := by
  have hd : 0 < deg F := Nat.cast_pos.mpr Module.finrank_pos
  rw [← mul_le_mul_iff_right₀ hd,balance,ha]
  constructor <;> intro h <;> linarith only [h]

#print axioms supported
#print axioms request_rh
#print axioms single_residue_erh
#print axioms below
#print axioms fixed_iff
#print axioms required_saving
end GreenGrid
