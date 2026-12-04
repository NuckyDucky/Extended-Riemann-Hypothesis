import PrimeHornOutsideIn
import PrimeHornFlipData

/-! A strict change of the smaller side at the completely split prime 829,
checked by integer products for the actual discriminant −23 trace shells. -/

namespace PrimeHorn
namespace Flip829

open Finset FieldTarget MeasureTheory Set SuperZetaResearch.LiuComparison
open SuperZetaResearch.Discriminant23SplitMass

private theorem count_eq {p : ℕ} (hp : 0 < p) : (codeHits p).card = sexticPrimeCodeCount p := by
  let : NeZero p := ⟨hp.ne'⟩
  have code {k : ℕ} (hk : k < p) :
      (k ^ 3 % p = (3*k^2+23) % p ∧ k ≠ 2 % p) ↔
      ((k : ZMod p)^3 - 3*(k : ZMod p)^2 - 23 = 0 ∧ (k : ZMod p) ≠ 2) := by
    have hr := ZMod.natCast_eq_natCast_iff' (k^3) (3*k^2+23) p
    have htwo := ZMod.natCast_eq_natCast_iff' k 2 p
    rw [Nat.mod_eq_of_lt hk] at htwo
    push_cast at hr htwo
    exact and_congr (by rw [← hr, sub_eq_zero, sub_eq_iff_eq_add, add_comm (23 : ZMod p)])
      (not_congr htwo.symm)
  let f (k : ↥(codeHits p)) : {n : ZMod p // n^3 - 3*n^2 - 23 = 0 ∧ n ≠ 2} :=
    ⟨(k.val : ZMod p), (code (mem_range.mp (mem_filter.mp k.property).1)).mp
      (mem_filter.mp k.property).2⟩
  have inj : Function.Injective f := by
    intro a b eq
    have h := congrArg (fun x => ZMod.val x.val) eq
    change (a.val : ZMod p).val = (b.val : ZMod p).val at h
    apply Subtype.ext
    simpa only [ZMod.val_natCast_of_lt (mem_range.mp (mem_filter.mp a.property).1),
      ZMod.val_natCast_of_lt (mem_range.mp (mem_filter.mp b.property).1)] using h
  have surj : Function.Surjective f := by
    intro x
    refine ⟨⟨x.val.val, mem_filter.mpr ⟨mem_range.mpr x.val.val_lt, (code x.val.val_lt).mpr ?_⟩⟩, ?_⟩
    · rw [ZMod.natCast_zmod_val]
      exact x.property
    · apply Subtype.ext
      exact ZMod.natCast_zmod_val x.val
  have h := Nat.card_congr (Equiv.ofBijective f ⟨inj,surj⟩)
  rw [Nat.card_eq_fintype_card, Fintype.card_coe] at h
  exact h

private theorem clipped {m : ℕ} (ha : 821 ≤ m) (hb : m ≤ 852) (k : ℕ) :
    (Nat.primesLE m).filter (fun p => m < 2*p ∧ sexticPrimeCodeCount p = k) =
      (checkedPrimes k).filter (fun p => p ≤ m ∧ m < 2*p) := by
  ext p
  simp only [checkedPrimes, mem_filter, Nat.mem_primesLE, Finset.mem_Icc]
  constructor
  · rintro ⟨⟨hpM,hp⟩, hband, hcode⟩
    exact ⟨⟨⟨by omega, by omega⟩, hp, (count_eq hp.pos).trans hcode⟩, hpM, hband⟩
  · rintro ⟨⟨_, hp, hcode⟩, hpM, hband⟩
    exact ⟨⟨hpM, hp⟩, hband, (count_eq hp.pos).symm.trans hcode⟩

theorem shell_products_at_829 {m : ℕ} (ha : 821 ≤ m) (hb : m ≤ 852) :
    0 < exactSplitShell m ∧ 0 < exactTraceShell m ∧
    (if m < 829 then (exactSplitShell m)^2 < exactTraceShell m
     else exactTraceShell m < (exactSplitShell m)^2) := by
  have h := product_comparisons ⟨m-821, by omega⟩
  dsimp only at h
  rw [show 821+(m-821)=m by omega] at h
  rw [exactSplitShell_eq_product, exactTraceShell_eq_product, threeCycleBand,
    clipped ha hb 0, clipped ha hb 3, classified.1, classified.2]
  exact h

theorem fixed_primes_821_to_853 :
    (Finset.Icc 821 853).filter (fun p => p.Prime ∧ sexticPrimeCodeCount p = 3) =
      {821,829,853} := by
  have h : (Finset.Icc 821 853).filter (fun p => p.Prime ∧ sexticPrimeCodeCount p = 3) =
      (checkedPrimes 3).filter (fun p => 821 ≤ p) := by
    ext p
    simp only [mem_filter, Finset.mem_Icc, checkedPrimes]
    constructor
    · rintro ⟨⟨hlo,hhi⟩, hp, he⟩
      exact ⟨⟨⟨by omega,hhi⟩,hp,(count_eq hp.pos).trans he⟩,hlo⟩
    · rintro ⟨⟨⟨_,hhi⟩,hp,he⟩,hlo⟩
      exact ⟨⟨hlo,hhi⟩,hp,(count_eq hp.pos).symm.trans he⟩
  rw [h,classified.2,last_fixed]

private theorem log_shell_bounds {a b : ℕ} {u : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hu : u ∈ Ioc (Real.log a) (Real.log b)) :
    a ≤ ⌈Real.exp u⌉₊ - 1 ∧ ⌈Real.exp u⌉₊ - 1 < b := by
  have hl : a < ⌈Real.exp u⌉₊ := Nat.lt_ceil.mpr
    ((Real.log_lt_iff_lt_exp (Nat.cast_pos.mpr ha)).mp hu.1)
  have hr : ⌈Real.exp u⌉₊ ≤ b := Nat.ceil_le.mpr
    ((Real.le_log_iff_exp_le (Nat.cast_pos.mpr hb)).mp hu.2)
  omega

theorem exact_reading_flips_at_829 :
    (∀ u ∈ Ioc (Real.log 821) (Real.log 829), 0 < exactTraceReading u) ∧
    (∀ u ∈ Ioc (Real.log 829) (Real.log 853), exactTraceReading u < 0) := by
  constructor
  · intro u hu
    obtain ⟨h1,h2⟩ := log_shell_bounds (a := 821) (b := 829) (by decide) (by decide) (by simpa using hu)
    obtain ⟨hs,_,h⟩ := shell_products_at_829 h1 (by omega)
    rw [ite_eq_left h2] at h
    have he := Real.log_lt_log (Nat.cast_pos.mpr (pow_pos hs 2)) (Nat.cast_lt.mpr h)
    rw [Nat.cast_pow, Real.log_pow] at he
    exact mul_pos (sub_pos.mpr (by simpa using he)) (Real.exp_pos _)
  · intro u hu
    obtain ⟨h1,h2⟩ := log_shell_bounds (a := 829) (b := 853) (by decide) (by decide) (by simpa using hu)
    obtain ⟨_,ht,h⟩ := shell_products_at_829 (by omega : 821 ≤ ⌈Real.exp u⌉₊ - 1) (by omega)
    rw [ite_eq_right (not_lt.mpr h1)] at h
    have he := Real.log_lt_log (Nat.cast_pos.mpr ht) (Nat.cast_lt.mpr h)
    rw [Nat.cast_pow, Real.log_pow] at he
    exact mul_neg_of_neg_of_pos (sub_neg.mpr (by simpa using he)) (Real.exp_pos _)

private theorem volume_pos_on_subinterval {g : ℝ → ℝ} (hg : Measurable g)
    (habs : ∀ u, |g u| = |exactTraceReading u|) {a b c d : ℝ} (ha : 0 ≤ a)
    (hac : a ≤ c) (hcd : c < d) (hdb : d ≤ b)
    (hpos : ∀ u ∈ Ioc c d, 0 < g u) (s : ℝ) : 0 < signedDiskVolume s g a b := by
  rw [signed_disk_volume_eq hg, integral_Icc_eq_integral_Ioc,
    setIntegral_pos_iff_support_of_nonneg_ae (f := fun u => max (g u) 0) (s := Ioc a b)
      (Filter.Eventually.of_forall fun _ => le_max_right _ _) (sextic_side_integrable hg habs ha)]
  have hs : Ioc c d ⊆ Function.support (fun u => max (g u) 0) ∩ Ioc a b := by
    intro u hu
    exact ⟨(lt_of_lt_of_le (hpos u hu) (le_max_left _ _)).ne', hac.trans_lt hu.1, hu.2.trans hdb⟩
  apply lt_of_lt_of_le _ (measure_mono (μ := volume) hs)
  rw [Real.volume_Ioc, ENNReal.ofReal_pos]
  exact sub_pos.mpr hcd
private theorem volume_zero_of_nonpos {g : ℝ → ℝ} (hg : Measurable g) {a b : ℝ}
    (h : ∀ u ∈ Ioc a b, g u ≤ 0) (s : ℝ) : signedDiskVolume s g a b = 0 := by
  rw [signed_disk_volume_eq hg, integral_Icc_eq_integral_Ioc]
  exact setIntegral_eq_zero_of_forall_eq_zero fun u hu => max_eq_right (h u hu)

theorem zero_local_minima_positive_join :
    negBlock (Real.log 821) (Real.log 829) = 0 ∧
    posBlock (Real.log 829) (Real.log 853) = 0 ∧
    0 < min (posBlock (Real.log 821) (Real.log 853)) (negBlock (Real.log 821) (Real.log 853)) := by
  have flip := exact_reading_flips_at_829
  have ha : 0 ≤ Real.log 821 := Real.log_nonneg (by norm_num)
  have hab : Real.log 821 < Real.log 829 := Real.log_lt_log (by norm_num) (by norm_num)
  have hbc : Real.log 829 < Real.log 853 := Real.log_lt_log (by norm_num) (by norm_num)
  refine ⟨volume_zero_of_nonpos sextic_reading_measurable.neg
    (fun u hu => neg_nonpos.mpr (flip.1 u hu).le) (-1),
    volume_zero_of_nonpos sextic_reading_measurable (fun u hu => (flip.2 u hu).le) 1, lt_min ?_ ?_⟩
  · exact volume_pos_on_subinterval sextic_reading_measurable (fun _ => rfl) ha
      le_rfl hab hbc.le flip.1 1
  · exact volume_pos_on_subinterval sextic_reading_measurable.neg (fun _ => abs_neg _) ha
      hab.le hbc le_rfl (fun u hu => neg_pos.mpr (flip.2 u hu)) (-1)

end Flip829
end PrimeHorn

#print axioms PrimeHorn.Flip829.shell_products_at_829
#print axioms PrimeHorn.Flip829.fixed_primes_821_to_853
#print axioms PrimeHorn.Flip829.exact_reading_flips_at_829
#print axioms PrimeHorn.Flip829.zero_local_minima_positive_join
