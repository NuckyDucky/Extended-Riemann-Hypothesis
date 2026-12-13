import SignedPrimePairSexticCorrection
import SignedPrimePairRatio

/-! Local spacing bounds, and a finite certificate interface. The numerical
bounds are explicit inputs. Lean does not execute the large prime sieve. -/
namespace FieldTarget.PrimePairs
open ArtinPrimitiveRootsConjecture MinimalCompositum PrimeHorn Finset
open scoped Classical
noncomputable section

theorem cluster_card {s : Finset ℕ} {t H : ℕ}
    (h : ∀ p ∈ s, t ≤ p ∧ p ≤ t+H ∧ p%12 = 1) :
    s.card ≤ H/12 + 1 := by
  rw [← card_range (H/12+1)]
  apply card_le_card_of_injOn (fun p => (p-t)/12)
  · intro p hp
    obtain ⟨h₁,h₂,_⟩ := h p hp
    rw [mem_coe,mem_range]
    change (p-t)/12 < H/12+1
    omega
  · intro p hp q hq he
    obtain ⟨h₁,_,h₃⟩ := h p hp
    obtain ⟨h₂,_,h₄⟩ := h q hq
    dsimp at he
    omega

theorem upper_support (P : PlaceChoices) {m p : ℕ} (hm : 46 ≤ m)
    (hp : p ∈ shell m) (hne : upperWeight p ≠ 0) : p%12 = 1 := by
  by_contra ht
  exact hne (by unfold upperWeight; rw [weight_at_minimal P hm hp,restrictedMark,ite_eq_right ht])

theorem no_active_twins (P : PlaceChoices) {m p : ℕ} (hm : 46 ≤ m)
    (hp : p ∈ shell m) (hq : p+2 ∈ shell m)
    (hn : upperWeight p ≠ 0) : upperWeight (p+2) = 0 := by
  by_contra h
  have h₁ := upper_support P hm hp hn
  have h₂ := upper_support P hm hq h
  omega

theorem active_246 (P : PlaceChoices) {m : ℕ} (hm : 46 ≤ m) (t : ℕ) :
    ((shell m).filter (fun p => upperWeight p ≠ 0 ∧ t ≤ p ∧ p ≤ t+246)).card ≤ 21 := by
  refine cluster_card (t := t) (H := 246) ?_
  intro p hp
  obtain ⟨ha,hb,hc,hd⟩ := mem_filter.mp hp
  exact ⟨hc,hd,upper_support P hm ha hb⟩

theorem removal_test (w : ℕ → ℝ) (s t : Finset ℕ) (hs : t ⊆ s)
    {L W D R : ℝ} (hw : ∀ p ∈ t, w p ≤ W) (hl : L ≤ ∑ p ∈ s, w p)
    (hd : ∑ p ∈ s, (w p)^2 ≤ D) (hr : 0 ≤ R) (hz : 0 < L-t.card*W)
    (ht : R*D < (L-t.card*W)^2) :
    R * (∑ p ∈ s \ t, (w p)^2) < (max (∑ p ∈ s \ t, w p) 0)^2 := by
  have he := sum_sdiff hs (f := w)
  have ht' : ∑ p ∈ t, w p ≤ t.card * W := by
    simpa only [sum_const,nsmul_eq_mul] using sum_le_sum hw
  have hsub : L-t.card*W ≤ ∑ p ∈ s \ t, w p := by linarith only [hl,he,ht']
  have hsq : ∑ p ∈ s \ t, (w p)^2 ≤ D :=
    le_trans (sum_le_sum_of_subset_of_nonneg sdiff_subset (fun _ _ _ => sq_nonneg _)) hd
  exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left hsq hr)
    (lt_of_lt_of_le ht (pow_le_pow_left₀ hz.le (hsub.trans (le_max_left _ _)) 2))

theorem rebound_survives_750 (w : ℕ → ℝ) (s t : Finset ℕ) (hs : t ⊆ s)
    (hw : ∀ p ∈ t, w p ≤ 47) (hl : 257068 ≤ ∑ p ∈ s, w p)
    (hd : ∑ p ∈ s, (w p)^2 ≤ 38416436000) (hc : t.card ≤ 750) :
    (1271/1000:ℝ) * (∑ p ∈ s \ t, (w p)^2) < (max (∑ p ∈ s \ t, w p) 0)^2 := by
  have hc' : (t.card:ℝ) ≤ 750 := by exact_mod_cast hc
  refine removal_test w s t hs hw hl hd (by norm_num) (by linarith) ?_
  have hx : (221818:ℝ) ≤ 257068-t.card*47 := by linarith
  exact lt_of_lt_of_le (by norm_num : (1271/1000:ℝ)*38416436000 < 221818^2)
    (pow_le_pow_left₀ (by norm_num) hx 2)

theorem rebound_count_ratio :
    (1271:ℕ) * (24197833 + 4*12093339) < 1000 * (24197833 - 2*12093339)^2 := by
  decide +kernel

end
end FieldTarget.PrimePairs

#print axioms FieldTarget.PrimePairs.cluster_card
#print axioms FieldTarget.PrimePairs.upper_support
#print axioms FieldTarget.PrimePairs.no_active_twins
#print axioms FieldTarget.PrimePairs.active_246
#print axioms FieldTarget.PrimePairs.removal_test
#print axioms FieldTarget.PrimePairs.rebound_survives_750
#print axioms FieldTarget.PrimePairs.rebound_count_ratio
