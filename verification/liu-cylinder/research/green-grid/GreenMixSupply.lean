import GreenMixPlan
import GreenMixPrime
import GreenMixBalance

/-! This is an arithmetic target for the field family. A field can be
selected after the common set of full cells has been given. -/
noncomputable section
namespace GreenMix
open ArtinPrimitiveRootsConjecture FieldTarget GreenTower GreenWaveCell GreenFieldEnergy
open GreenFixedCharge GreenFixedCoverage Finset Real Filter

variable {K : Type*} [Field K] [NumberField K]

def Supply (S : Finset (Over K)) (δ u : ℝ) : Prop :=
  ∀ T, Full (u+1) (stop δ u) T → ∃ E ∈ S,
    baseline (top δ u) (W δ u T) ≤ splitMass E.M (top δ u) (W δ u T) + exp (u/2)

theorem supply_eq {S : Finset (Over K)} {δ u : ℝ} (hu : 2 ≤ u) :
    Supply S δ u ↔ Selected S δ u := by
  unfold Supply Selected
  refine forall_congr' fun T => forall_congr' fun h => exists_congr fun E =>
    and_congr_right fun _ => ?_
  rw [transpose E hu h,sub_le_iff_le_add']

theorem supply_iff_selected : Cofinal (Supply (K := K)) ↔ Cofinal (Selected (K := K)) :=
  ⟨weaken (fun _ _ _ _ hu => (supply_eq hu).mp),
    weaken (fun _ _ _ _ hu => (supply_eq hu).mpr)⟩

theorem shortage {Z : ℂ → ℂ} (hZ : IsDedekindZeta K Z) {w : ℂ}
    (hw : 1/2 < w.re) (h1 : w.re < 1) (hz : Z w = 0)
    (S : Finset (Over K)) (hne : S.Nonempty) {D k : ℝ}
    (hd : 0 < D) (hk : 0 < k) (hkr : k < (1+D/2)*(w.re-1/2)) :
    ∀ᶠ u : ℝ in atTop, ∃ T : Finset ℕ, ∀ δ ≥ D,
      Full (u+1) (stop δ u) T ∧ ∀ E ∈ S,
        splitMass E.M (top δ u) (W δ u T) + 2*exp (k*u) <
          baseline (top δ u) (W δ u T) := by
  filter_upwards [persistent hZ hw h1 hz S hne hd hk hkr,
    eventually_ge_atTop (2:ℝ)] with u h hu
  obtain ⟨T,hT⟩ := h
  refine ⟨T,fun δ hδ => ⟨(hT δ hδ).1,fun E hE => ?_⟩⟩
  have hh := ((hT δ hδ).2 E hE).1
  rw [transpose E hu (hT δ hδ).1] at hh
  linarith only [hh]

theorem supply_iff (F : Type) [Field F] [NumberField F] [IsGalois ℚ F] :
    Cofinal (Supply (K := F)) ↔ DedekindZetaRH F :=
  supply_iff_selected.trans (selected_iff F)

/- Only selections where the base misses its allowance require an improvement.
The finite list may be empty of proper extensions, and can include the base. -/
variable (F : Type) [Field F] [NumberField F] [IsGalois ℚ F]

def Improve (S : Finset (Over F)) (δ u : ℝ) : Prop :=
  ∀ T, Full (u+1) (stop δ u) T →
    let b := baseline (top δ u) (W δ u T) - splitMass F (top δ u) (W δ u T) - exp (u/2)
    0 < b → ∃ E ∈ S, b ≤
      splitMass E.M (top δ u) (W δ u T) - splitMass F (top δ u) (W δ u T)

theorem small_gap : Cofinal (Supply (K := F)) ↔ Cofinal (Improve F) := by
  classical
  constructor
  · refine weaken ?_
    intro S δ u _ _ h T ht
    dsimp only
    intro _
    obtain ⟨E,he,hp⟩ := h T ht
    exact ⟨E,he,by linarith only [hp]⟩
  · intro h D hd
    let B : Over F := { M := F, emb := AlgHom.id ℚ F }
    obtain ⟨S,_,hs⟩ := h D hd
    refine ⟨insert B S,insert_nonempty _ _,fun t => ?_⟩
    obtain ⟨u,hu,δ,hδ,hp⟩ := hs t
    refine ⟨u,hu,δ,hδ,fun T ht => ?_⟩
    by_cases h : baseline (top δ u) (W δ u T) ≤ splitMass F (top δ u) (W δ u T) + exp (u/2)
    · exact ⟨B,mem_insert_self _ _,h⟩
    · obtain ⟨E,he,hg⟩ := hp T ht (by linarith only [h])
      exact ⟨E,mem_insert_of_mem he,by linarith only [hg]⟩

theorem improve_iff : Cofinal (Improve F) ↔ DedekindZetaRH F :=
  (small_gap F).symm.trans (supply_iff F)

theorem arithmetic_erh
    (payments : ∀ (L : Type) [Field L] [NumberField L] [IsGalois ℚ L],
      (∃ ζ : L, IsPrimitiveRoot ζ 12) → (Discriminant23GaloisField →ₐ[ℚ] L) →
      Cofinal (Improve L))
    (M : Type*) [Field M] [NumberField M] : DedekindZetaRH M :=
  allRH_of_twelfth_root_sextic_overfield_RH
    (fun L _ _ _ hz hi => (improve_iff L).mp (payments L hz hi)) M

#print axioms supply_eq
#print axioms shortage
#print axioms supply_iff
#print axioms small_gap
#print axioms improve_iff
#print axioms arithmetic_erh
end GreenMix
