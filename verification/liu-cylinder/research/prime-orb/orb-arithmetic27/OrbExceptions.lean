import OrbRare
import OrbCount

/-!
## Exceptions over all directions, with a common bound independent of scale

The exceptional set consists of midpoints where one direction stays high
on the entire central window. Outside it the dip may be at a different
point for each direction.
-/
noncomputable section
namespace OrbArithmetic.Windows
open Filter Real NumberField FieldTarget
open OAI.NumberTheory.Transcendence.Tensor
open OAI.NumberTheory.ExtendedRiemannHypothesis
open Primes Activation Activation.High Activation.Extraction
open private step from OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.High.Bridge
open private tlog eventually_log from OrbitSchedule
open private lo seed_pool from OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.High.Seed
set_option linter.concreteInstances false
set_option maxRecDepth 5000
set_option maxHeartbeats 950000

variable {K : Type} [Field K] [NumberField K] [IsGalois ℚ K]
  {Q : DigitPrime K} {sa : ScaleParams}

attribute [local instance] Mask.law LocalData.envelope Sensors.law Gain.law readKnowledge
open private bounds from OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.High.Seed
open scoped Classical

def badMids (K : Type) [Field K] [NumberField K] {q : ℕ} {P : ScaleParams}
    (s : Scale q P) (F : ℝ) : Finset ℝ :=
  Finset.univ.biUnion fun g : Gal(K/ℚ) =>
    hotMids s (Module.finrank ℚ K) (primeWeight g⁻¹) F

omit [IsGalois ℚ K] in
lemma bad_subset {q : ℕ} {P : ScaleParams} (s : Scale q P) (F : ℝ) :
    badMids K s F ⊆ mids s := by
  intro z hz
  obtain ⟨_,_,hz⟩ := Finset.mem_biUnion.mp hz
  exact (Finset.mem_filter.mp hz).1

omit [IsGalois ℚ K] in
lemma dip {q : ℕ} {P : ScaleParams} (s : Scale q P) (F : ℝ)
    {z : ℝ} (hz : z ∈ mids s) (good : z ∉ badMids K s F) (g : Gal(K/ℚ)) :
    ∃ x ∈ (Batch.mk .first z).window (radius P),
      x*s.X ∈ s.H.carrier ∧
      s.core.weight x (primeWeight g⁻¹) < log q / Module.finrank ℚ K + F / s.m := by
  by_contra! h
  refine good (Finset.mem_biUnion.mpr ⟨g,Finset.mem_univ _,Finset.mem_filter.mpr ⟨hz,?_⟩⟩)
  intro x hx
  have hin := mids_cover s hz hx
  exact ⟨(bounds s hin).2,h x hx hin⟩

omit [IsGalois ℚ K] in
theorem Rare.midpoints {F N : ℝ} (hr : Rare Q sa F N) :
    ∀ᶠ s in Scale.large Q.q sa, ∀ g : Gal(K/ℚ),
      ((hotMids s (Module.finrank ℚ K) (primeWeight g⁻¹) F).card:ℝ) < N := by
  filter_upwards [hr.card] with s hs g
  refine hs g _ (fun _ h => (Finset.mem_filter.mp h).2) ?_
  intro z hz y hy
  exact (seed_pool s).apart (Finset.mem_filter.mp hz).1 (Finset.mem_filter.mp hy).1

theorem Rare.all_directions {F N : ℝ} (hr : Rare Q sa F N) :
    ∀ᶠ s in Scale.large Q.q sa, (badMids K s F).card ≤ Module.finrank ℚ K * ⌈N⌉₊ := by
  have hcard : Fintype.card Gal(K/ℚ) = Module.finrank ℚ K := by
    rw [← Nat.card_eq_fintype_card,IsGalois.card_aut_eq_finrank]
  filter_upwards [hr.midpoints] with s hs
  unfold badMids
  refine Finset.card_biUnion_le.trans ?_
  calc
    _ ≤ ∑ _ : Gal(K/ℚ), ⌈N⌉₊ :=
      Finset.sum_le_sum fun g _ => by exact_mod_cast (hs g).le.trans (Nat.le_ceil N)
    _ = _ := by simp [hcard]

omit [IsGalois ℚ K] in
lemma many (Q : DigitPrime K) (sa : ScaleParams) (B : ℕ) :
    ∀ᶠ s in Scale.large Q.q sa, B < s.H.card := by
  filter_upwards [(tlog.const_mul_atTop sa.c_pos).eventually
    (eventually_gt_atTop (B:ℝ))] with s hs
  exact_mod_cast hs.trans_le s.regH.le_card

/-- A single exceptional set works simultaneously for every direction. -/
theorem uniform_exceptions (Q : DigitPrime K) (hq : 1000000 ≤ Q.q) (sa : ScaleParams) :
    ∃ (F : ℝ) (B : ℕ), 0 < F ∧ ∀ᶠ s in Scale.large Q.q sa,
      (badMids K s F).card ≤ B ∧
      s.H.card - B ≤ (mids s \ badMids K s F).card ∧
      ∀ z ∈ mids s \ badMids K s F, ∀ g : Gal(K/ℚ),
        ∃ x ∈ (Batch.mk .first z).window (radius sa), x*s.X ∈ s.H.carrier ∧
          s.core.weight x (primeWeight g⁻¹) < log Q.q / Module.finrank ℚ K + F / s.m := by
  obtain ⟨F,N,hF,_,hr⟩ := rare Q hq sa
  refine ⟨F,Module.finrank ℚ K * ⌈N⌉₊,hF,?_⟩
  filter_upwards [hr.all_directions] with s hs
  refine ⟨hs,?_,fun _ hz => dip s F (Finset.mem_sdiff.mp hz).1 (Finset.mem_sdiff.mp hz).2⟩
  rw [Finset.card_sdiff_of_subset (bad_subset s F),mids_card]
  omega

/-- One interval admits a dip in every direction. Each direction is
free to use a different point of that interval. -/
theorem simultaneous_dip (Q : DigitPrime K) (hq : 1000000 ≤ Q.q) (sa : ScaleParams) :
    ∃ F : ℝ, 0 < F ∧ ∀ᶠ s in Scale.large Q.q sa,
      ∃ z ∈ mids s, ∀ g : Gal(K/ℚ), ∃ x ∈ (Batch.mk .first z).window (radius sa),
        x*s.X ∈ s.H.carrier ∧
        s.core.weight x (primeWeight g⁻¹) < log Q.q / Module.finrank ℚ K + F / s.m := by
  obtain ⟨F,B,hF,h⟩ := uniform_exceptions Q hq sa
  refine ⟨F,hF,?_⟩
  filter_upwards [h,many Q sa B] with s hs hb
  obtain ⟨z,hz⟩ := Finset.card_pos.mp ((Nat.sub_pos_of_lt hb).trans_le hs.2.1)
  exact ⟨z,(Finset.mem_sdiff.mp hz).1,hs.2.2 z hz⟩

theorem signed_no_excess (Q : DigitPrime K) (hq : 1000000 ≤ Q.q) (sa : ScaleParams) :
    ∀ᶠ s in Scale.large Q.q sa, ∀ g : Gal(K/ℚ), ¬ s.Excess g := by
  obtain ⟨F,_,h⟩ := simultaneous_dip Q hq sa
  filter_upwards [h,Scale.tendsto_b_real.eventually (eventually_ge_atTop F)] with s hs hb g he
  obtain ⟨_,_,allg⟩ := hs
  obtain ⟨x,_,hx,small⟩ := allg g
  have high := he _ hx
  rw [show Xval s.b s.m = s.X from rfl,mul_div_cancel_right₀ _ s.X_pos.ne'] at high
  exact small.not_ge ((add_le_add le_rfl (div_le_div_of_nonneg_right hb
    (Nat.cast_nonneg _))).trans high)

#print axioms uniform_exceptions
#print axioms simultaneous_dip
#print axioms signed_no_excess
end OrbArithmetic.Windows
