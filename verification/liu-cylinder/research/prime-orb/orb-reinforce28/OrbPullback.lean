import OrbWeighted
import AxisLayerDensity

/-! Restore the old two-unit normalization **before** spending the
logarithmic error. Any cofinite change is harmless on the moving cores. -/
noncomputable section
namespace PrimeOrb.Pullback
open Filter Real FieldTarget NumberField OrbArithmetic.Common
open OAI.NumberTheory.ExtendedRiemannHypothesis Primes
open private eventually_log from OrbitSchedule
open scoped Classical
set_option linter.concreteInstances false
set_option maxHeartbeats 1400000
set_option maxRecDepth 6000
variable {q : ℕ} {P : ScaleParams}

theorem lower {s : Scale q P} {u : ℝ} (hu : u ∈ s.H.carrier) {p : Nat.Primes}
    (hp : p ∈ s.core.primes (u/s.X)) :
    (s.m:ℝ)^2 * (s.b:ℝ)^98 ≤ (p.val:ℝ) := by
  have h := (s.regL.subset (s.regL.core_subset (s.core.mem_primes.mp hp))).1
  have g := h.trans (mul_le_mul_of_nonneg_right
    (div_le_div_of_nonneg_right (s.regH.subset hu).2 s.X_pos.le) (Nat.cast_nonneg _))
  have hb : 0 < (s.b:ℝ) := by exact_mod_cast s.b_pos
  rw [div_mul_eq_mul_div,div_le_div_iff₀ hb s.X_pos,one_mul,s.X_eq] at g
  apply (mul_le_mul_iff_left₀ (pow_pos hb 2)).mp
  convert g using 1 <;> ring

theorem escape {s : Scale q P} {u : ℝ} (hu : u ∈ s.H.carrier) {p : Nat.Primes}
    (hp : p ∈ s.core.primes (u/s.X)) : s.m ≤ p.val := by
  have h : (1:ℝ) ≤ s.b := by exact_mod_cast s.b_pos
  have g : (1:ℝ) ≤ s.m := by exact_mod_cast s.m_pos
  have e : (s.m:ℝ) ≤ (p.val:ℝ) :=
    (le_self_pow₀ g (by decide : 2 ≠ 0)).trans
      ((le_mul_of_one_le_right (sq_nonneg _) (one_le_pow₀ h)).trans (lower hu hp))
  exact_mod_cast e

theorem rescale {w w' : Nat.Primes → ℝ} {c : ℝ}
    (same : ∀ᶠ p in cofinite, w' p = c * w p) (q : ℕ) (P : ScaleParams) :
    ∀ᶠ s in Scale.large q P, ∀ u ∈ s.H.carrier,
      s.core.weight (u/s.X) w' = c * s.core.weight (u/s.X) w := by
  obtain ⟨N,hN⟩ := ((eventually_cofinite.mp same).image Subtype.val).bddAbove
  filter_upwards [Scale.tendsto_m.eventually (eventually_gt_atTop N)] with s hs u hu
  rw [Band.weight,Band.weight,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro p hp
  by_contra ne
  exact hs.not_ge ((escape hu hp).trans (hN (Set.mem_image_of_mem _ ne)))

variable {K : Type} [Field K] [NumberField K] [IsGalois ℚ K]

theorem normalized (Q : DigitPrime K) (hq : 1000000 ≤ Q.q)
    (d : ℕ) (hd : 0 < d) (w : Nat.Primes → ℝ) {ι : Type} [Fintype ι]
    (g : ι → Gal(K/ℚ)) (a : ι → ℝ) (pos : ∀ i, 0 ≤ a i) (one : ∑ i, a i = 1)
    (same : ∀ᶠ p in cofinite, w p =
      ((Module.finrank ℚ K:ℝ)/d) * blend g a p) (P : ScaleParams) :
    ∀ᶠ s in Scale.large Q.q P,
      ¬ BandExcess s.b s.m Q.q s.H s.core d w := by
  obtain ⟨A,_,late⟩ := logarithmic Q hq P
  let c := (Module.finrank ℚ K:ℝ)/d
  have hk : 0 < (Module.finrank ℚ K:ℝ) := by exact_mod_cast Module.finrank_pos
  have hc : 0 < c := by unfold c; positivity
  filter_upwards [late,rescale same Q.q P,eventually_log (c*A)] with s dip eq fits
  obtain ⟨u,mem,small⟩ := dip.mix
  intro ex
  have big := ex u mem
  change Real.log (Q.q:ℝ) / d + (s.b:ℝ)/s.m ≤ s.core.weight (u/s.X) w at big
  rw [eq u mem] at big
  have h : c * (Real.log (Q.q:ℝ)/Module.finrank ℚ K) = Real.log Q.q / d := by
    unfold c
    field_simp
  have low := mul_lt_mul_of_pos_left (small ι g a pos one) hc
  rw [mul_add,h,←mul_div_assoc,←mul_assoc] at low
  exact low.not_ge (le_trans (add_le_add le_rfl
    (div_le_div_of_nonneg_right fits (Nat.cast_nonneg _))) big)

open FieldTarget.LiuOneWeight (θ)

theorem same_old [Fintype Gal(K/ℚ)] :
    ∀ᶠ p in cofinite, LiuOneWeight.weight K p =
      ((Module.finrank ℚ K:ℝ)/(2:ℕ)) *
        blend id (Embedded.coefficient (RingHom.id K) θ) p := by
  filter_upwards [AxisLayer.total K] with p hp
  have idsum : (∑ g : Gal(K/ℚ),
      if ∀ x, g ((RingHom.id K) x) = (RingHom.id K) x then primeWeight g p else 0) =
      primeWeight (1 : Gal(K/ℚ)) p := by
    rw [Finset.sum_eq_single 1]
    · simp
    · intro g _ ne
      exact ite_eq_right (fun h => ne (AlgEquiv.ext h))
    · simp
  have eq : blend id (Embedded.coefficient (RingHom.id K) θ) p =
      (dLog p - θ * primeWeight (1 : Gal(K/ℚ)) p) / Embedded.normal K K θ := by
    rw [← hp,← idsum,blend,Finset.mul_sum,←Finset.sum_sub_distrib,Finset.sum_div]
    apply Finset.sum_congr rfl
    intro g _
    by_cases e : ∀ x, g x = x <;>
      simp [Embedded.coefficient,e] <;> ring
  rw [eq,LiuOneWeight.weight,LiuOneWeight.rational_weight,Embedded.normal,LiuOneWeight.scale]
  have hk : (Module.finrank ℚ K:ℝ) ≠ 0 := by exact_mod_cast Module.finrank_pos.ne'
  push_cast
  have he : 1 - θ / Module.finrank ℚ K ≠ 0 :=
    (mul_pos_iff_of_pos_left (show 0 < (Module.finrank ℚ K:ℝ) by exact_mod_cast Module.finrank_pos)).mp
      (Embedded.normal_pos K K LiuOneWeight.range.1.le
        (LiuOneWeight.range.2.trans_lt (by norm_num))) |>.ne'
  field_simp

theorem old_at (Q : DigitPrime K) (hq : 1000000 ≤ Q.q) (P : ScaleParams) :
    ∀ᶠ s in Scale.large Q.q P,
      ¬ BandExcess s.b s.m Q.q s.H s.core 2 (LiuOneWeight.weight K) := by
  let : Fintype Gal(K/ℚ) := Fintype.ofFinite _
  have ht := LiuOneWeight.range.1.le
  have hu : θ < 1 := LiuOneWeight.range.2.trans_lt (by norm_num)
  exact normalized Q hq 2 (by decide) _ id (Embedded.coefficient (RingHom.id K) θ)
    (fun g => (Embedded.coefficient_pos _ ht hu g).le) (Embedded.mass_one _ ht hu) same_old P

theorem old_all : LiuOneWeight.AllTests := by
  intro k _ _ _
  obtain ⟨Q,hq⟩ := hasDigitPrimes k 1000000
  obtain ⟨f,hf,_⟩ := existsContinuation k
  obtain ⟨F,hF,_⟩ := existsContinuation ℚ
  exact LiuLayer.smooth_of_band (LiuOneWeight.analytic hf hF)
    (Single.to_band ⟨Q.q,Q.prime_q.one_lt,old_at Q hq.le⟩)

theorem through_original : _root_.ExtendedRiemannHypothesis.Statement :=
  LiuOneWeight.conclusion old_all

#print axioms lower
#print axioms escape
#print axioms rescale
#print axioms normalized
#print axioms same_old
#print axioms old_at
#print axioms old_all
#print axioms through_original
end PrimeOrb.Pullback
