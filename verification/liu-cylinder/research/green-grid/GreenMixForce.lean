import GreenMixLower
import GreenMixField
import GreenMixSubset

/-! The common signed shortage on full cells, for the actual field scores. -/
noncomputable section
namespace GreenMix
open FieldTarget GreenTower GreenFieldEnergy GreenWaveCell Filter DyadicPrimeWindow
open ArtinPrimitiveRootsConjecture

variable {K : Type*} [Field K] [NumberField K] {Z : ℂ → ℂ} {w : ℂ}
  (hZ : IsDedekindZeta K Z) (hw : 1/2 < w.re) (h1 : w.re < 1) (hz : Z w = 0)
  (S : Finset (Over K)) {R k : ℝ}

include hZ hw h1 hz in
theorem forced (hr : 1 < R) (hk : 0 < k) (hkr : k < R*(w.re-1/2)) :
    ∀ᶠ a : ℝ in atTop, ∀ l : Over K → ℝ, (∀ E ∈ S, 0 ≤ l E) → (∑ E ∈ S, l E) = 1 →
      Real.exp (k*a) < pos (fun i => ∑ E ∈ S, l E * centeredSplitPrimeCellScore E.M i)
        a (R*a) := by
  let z := w - ((1/2:ℝ):ℂ)
  have he : z.re = w.re - 1/2 := by simp [z]
  let g := fun E : Over K => logWindow (centeredDedekindPrimeScore E.M) (1/2)
  choose Φ P hp using fun E : Over K => field hZ hw h1 hz E
  have h := common S g Φ P (z := z) (c := multiplier w)
    (by rw [he];linarith) (by rw [he];linarith) (multiplier_ne_zero (by linarith))
    (fun E _ => hp E) hr hk (by rwa [he])
  filter_upwards [h,field_area S] with a h' ha
  intro l hl he
  have eq := ha (R-1) (by linarith) l
  rw [add_sub_cancel] at eq
  rw [← eq]
  exact h' l hl he

def Full (a b : ℝ) (T : Finset ℕ) : Prop :=
  T ⊆ s a b ∧ ∀ i ∈ T, a ≤ Real.log (i:ℝ) ∧ Real.log ((i+1:ℕ):ℝ) ≤ b

def total (E : Over K) (a b : ℝ) (T : Finset ℕ) : ℝ :=
  ∑ i ∈ T, h a b i * centeredSplitPrimeCellScore E.M i

include hZ hw h1 hz in
theorem common_cells (hne : S.Nonempty) (hr : 1 < R) (hk : 0 < k)
    (hkr : k < R*(w.re-1/2)) :
    ∀ᶠ a : ℝ in atTop, ∃ T, Full a (R*a) T ∧
      ∀ E ∈ S, 2*Real.exp (k*a) < total E a (R*a) T := by
  have hp : 0 < w.re-1/2 := by linarith
  obtain ⟨r,h,h'⟩ := exists_between (max_lt hr ((div_lt_iff₀ hp).mpr hkr))
  obtain ⟨hr',hkr'⟩ := max_lt_iff.mp h
  obtain ⟨t,ht,ht'⟩ := exists_between ((div_lt_iff₀ hp).mp hkr')
  have hc := subset S hne hk hr ⟨t,r,ht,hr',h',forced hZ hw h1 hz S hr' (hk.trans ht) ht'⟩
  filter_upwards [hc] with a ha
  obtain ⟨T,hT,hf,hE⟩ := ha
  exact ⟨T,⟨hT,hf⟩,hE⟩

#print axioms forced
#print axioms common_cells
end GreenMix
