import CylinderEscape

namespace CylinderBand
open MeasureTheory Set Real
noncomputable section

variable (S : Finset ℕ) (w : ℕ → ℝ) (a b l c : ℝ)

open PrimeHorn Filter
open scoped Classical

def jointEnergy (P : PlaceChoices) (N : ℕ) (a b l : ℝ) :=
  ∑ i ∈ labels, size i * energy (sample N) (classWeight P i.1 i.2) a b l (1/24)

theorem finite_escape (P : PlaceChoices) (N : ℕ) {B g : ℝ}
    (hl : 0 ≤ l) (hg : 0 ≤ g) (hB : 0 < B)
    (ht : B * jointEnergy P N a b l < (exp (a/2)*(l*g))^2)
    {i : Label} (hi : i ∈ labels) {E : Set ℝ} (hE : MeasurableSet E)
    (hsub : E ⊆ Icc a b) (hb : volume.real E ≤ B) :
    ∃ u ∈ Icc 0 l, decoded (sample N) P i.1 i.2 (masked l E u) < B*(1/24)+g := by
  by_contra! h
  have hp := forced_energy (sample N) (classWeight P i.1 i.2) a b l (1/24)
    hE hsub hl (by norm_num) hg hB hb (fun u hu => by
      rw [← decoded_dilation _ _ _ _ _ (label_parts hi).1 (sample_unit N)]
      exact h u hu)
  apply ht.not_ge
  refine hp.trans (mul_le_mul_of_nonneg_left ?_ hB.le)
  refine (le_mul_of_one_le_left (nonneg_energy ..) (size_min i)).trans ?_
  exact Finset.single_le_sum (f := fun j : Label =>
    size j * energy (sample N) (classWeight P j.1 j.2) a b l (1/24))
    (fun j _ => mul_nonneg (zero_le_one.trans (size_min j)) (nonneg_energy ..)) hi

/-- A finite threshold with no assumption on the start a. The hypothesis
is a bound on the whole joint energy, including the diagonal. -/
theorem finite_unit (P : PlaceChoices) (N : ℕ) (hl : 0 < l)
    (ht : jointEnergy P N a b l < l)
    {i : Label} (hi : i ∈ labels) {E : Set ℝ} (hE : MeasurableSet E)
    (hsub : E ⊆ Icc a b) (hb : volume.real E ≤ l) :
    ∃ u ∈ Icc 0 l, decoded (sample N) P i.1 i.2 (masked l E u) < l*(1/24)+exp (-(a/2)) := by
  apply finite_escape a b l P N hl.le (exp_pos _).le hl _ hi hE hsub hb
  rw [mul_left_comm (exp _) l,← exp_add,add_neg_cancel,exp_zero,mul_one,pow_two]
  exact mul_lt_mul_of_pos_left ht hl

def radius (T δ : ℝ) := δ/1000 * (T/2-δ*T)
def cutoff (T : ℝ) := ⌊exp (2*T)⌋₊
def bandWeight (T u : ℝ) (L : Set ℝ) (p : ℕ) :=
  L.indicator (fun _ => primeFactor p) (u + log p - T)
def shiftBand (T v l : ℝ) (L : Set ℝ) :=
  (fun y : ℝ => v+l-T+y) ⁻¹' L

theorem shift_width (T v l : ℝ) (L : Set ℝ) :
    volume.real (shiftBand T v l L) = volume.real L := by
  unfold Measure.real shiftBand
  rw [measure_preimage_add]

theorem shifted_mask (T v l u : ℝ) (L : Set ℝ) :
    masked l (shiftBand T v l L) u = bandWeight T (v+u) L := by
  funext p
  have hm : u + (log p-l) ∈ shiftBand T v l L ↔ v+u+log p-T ∈ L := by
    change v+l-T+(u+(log p-l)) ∈ L ↔ _
    rw [show v+l-T+(u+(log p-l))=v+u+log p-T by ring]
  simp only [masked,bandWeight,Set.indicator,hm]

theorem shifted_subset {T v R l : ℝ} {L : Set ℝ} (hl : 0 ≤ l)
    (hv : -R ≤ v) (hv' : v+l ≤ R) (hL : L ⊆ Icc (-R) R) :
    shiftBand T v l L ⊆ Icc (T-2*R) (T+2*R) := by
  intro y hy
  obtain ⟨h1,h2⟩ : -R ≤ v+l-T+y ∧ v+l-T+y ≤ R := hL hy
  exact ⟨by linarith, by linarith⟩

theorem cutoff_log {T : ℝ} (ht : 0 ≤ T) : log (cutoff T) ≤ 2*T := by
  have h : 1 ≤ cutoff T := Nat.le_floor (by simpa using
    (one_le_exp (by linarith : 0 ≤ 2*T)))
  have hp : (0:ℝ) < cutoff T := by exact_mod_cast h
  exact (log_le_iff_le_exp hp).mpr (Nat.floor_le (exp_pos _).le)

/-- Every nonzero contribution from a good prime fits the finite sum. -/
theorem complete_sample {T δ u : ℝ} (ht : 0 ≤ T) (hd' : δ < 1/1000)
    (hu : -radius T δ ≤ u) {L : Set ℝ} (hL : L ⊆ Icc (-radius T δ) (radius T δ))
    {p : ℕ} (hp : Nat.Prime p) (h2 : p ≠ 2) (h3 : p ≠ 3) (h23 : p ≠ 23) (hw : bandWeight T u L p ≠ 0) :
    p ∈ sample (cutoff T) := by
  have hmem : u+log p-T ∈ L := by
    by_contra h
    exact hw (Set.indicator_of_notMem h _)
  have hr : 2*radius T δ ≤ T := by
    unfold radius
    nlinarith only [ht,mul_nonneg (sq_nonneg δ) ht,mul_le_mul_of_nonneg_right hd'.le ht]
  have hlog : log p ≤ 2*T := by linarith [(hL hmem).2]
  have hN : p ≤ cutoff T := Nat.le_floor ((log_le_iff_le_exp
    (show (0:ℝ) < p by exact_mod_cast hp.pos)).mp hlog)
  have hu12 : FieldTarget.PrimePairs.ClassReadout.unit12 p := by
    have h2' : ¬ 2 ∣ p := fun h => h2 ((Nat.prime_dvd_prime_iff_eq (by decide : Nat.Prime 2) hp).mp h).symm
    have h3' : ¬ 3 ∣ p := fun h => h3 ((Nat.prime_dvd_prime_iff_eq (by decide : Nat.Prime 3) hp).mp h).symm
    unfold FieldTarget.PrimePairs.ClassReadout.unit12
    omega
  exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hp.pos,hN⟩,hp,h23,hu12⟩

/-- A cofinal bound for one scalar rules out persistence in any of the
twelve classes, for all log bands on each selected scale. -/
theorem cofinal_windows (P : PlaceChoices) {δ B l : ℝ} (hd : 0 < δ)
    (hB : 0 < B) (hl : 0 < l)
    (h : ∀ t : ℝ, ∃ T ≥ t,
      B * test P (cutoff T) 0 T (radius T δ) l ≤ l^2/2 * exp (2*δ*T)) :
    ∀ t : ℝ, ∃ T ≥ t, 0 ≤ T ∧
      ∀ i ∈ labels, ∀ L : Set ℝ, MeasurableSet L →
        L ⊆ Icc (-radius T δ) (radius T δ) → volume.real L ≤ B →
        ∀ v : ℝ, -radius T δ ≤ v → v+l ≤ radius T δ →
          ∃ u ∈ Icc v (v+l), decoded (sample (cutoff T)) P i.1 i.2 (bandWeight T u L)
            < B*(1/24)+gap T (radius T δ) δ := by
  obtain ⟨t₀,h₀⟩ := eventually_atTop.mp
    (all_escape (η:=0) le_rfl (show 0 < 2*δ by positivity) hB hl)
  intro t
  obtain ⟨T,ht,hT⟩ := h (max (max t 0) t₀)
  have hpos := (le_max_right t 0).trans ((le_max_left _ _).trans ht)
  refine ⟨T,(le_max_left t 0).trans ((le_max_left _ _).trans ht),hpos,?_⟩
  intro i hi L hL hsub hb v hv hv'
  have hm : MeasurableSet (shiftBand T v l L) := hL.preimage (measurable_const.add measurable_id)
  obtain ⟨u,hu,he⟩ := h₀ T ((le_max_right _ _).trans ht) P (cutoff T) 0 (radius T δ)
    (cutoff_log hpos) (by simp) hT i hi _ hm (shifted_subset hl.le hv hv' hsub)
    (by rw [shift_width]; exact hb)
  rw [shifted_mask] at he
  exact ⟨v+u,⟨by linarith [hu.1],by linarith [hu.2]⟩,he⟩

end
end CylinderBand

#print axioms CylinderBand.finite_escape
#print axioms CylinderBand.finite_unit
#print axioms CylinderBand.shift_width
#print axioms CylinderBand.shifted_mask
#print axioms CylinderBand.shifted_subset
#print axioms CylinderBand.cutoff_log
#print axioms CylinderBand.complete_sample
#print axioms CylinderBand.cofinal_windows
