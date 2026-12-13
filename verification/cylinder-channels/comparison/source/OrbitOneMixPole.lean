import OrbitOnePole
import OrbitOneMix

/-!
# A finite physical mixture, selected once for the entire pole window

The direction and regularity constant are uniform in the digit base.
All shifts use one list of components and one probability vector. For
any finite test, one of those same components beats the target.
-/
namespace FieldTarget.OrbitOneMix
open Real Filter OrbitRescale Finset
open OAI.NumberTheory.ExtendedRiemannHypothesis.Primes
open OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Gaussian
open private log_budget from OrbitRates

theorem component {J : Finset ℤ} {a : ℤ → ℝ} {S : Finset ℝ} {f : ℝ → ℝ} {T : ℝ}
    (u : ℤ → ℝ → ℝ)
    (ha : ∀ i ∈ J, 0 ≤ a i) (ha' : ∑ i ∈ J, a i = 1)
    (hf : ∀ s ∈ S, 0 ≤ f s) (hf' : ∑ s ∈ S, f s = 1)
    (h : ∀ s ∈ S, T < ∑ i ∈ J, a i * u i s) :
    ∃ i ∈ J, T < ∑ s ∈ S, f s * u i s := by
  have hv : ∃ s ∈ S, 0 < f s := by
    by_contra! he
    have hz := sum_nonpos he
    rw [hf'] at hz
    exact one_pos.not_ge hz
  obtain ⟨s,hs,hp⟩ := hv
  by_contra! hn
  have hh : (∑ s ∈ S, f s * T) < ∑ s ∈ S, f s * ∑ i ∈ J, a i * u i s :=
    sum_lt_sum (fun t ht => mul_le_mul_of_nonneg_left (h t ht).le (hf t ht))
      ⟨s,hs,mul_lt_mul_of_pos_left (h s hs) hp⟩
  apply hh.not_ge
  simp_rw [mul_sum]
  rw [sum_comm]
  calc
    _ = ∑ i ∈ J, a i * ∑ t ∈ S, f t * u i t := by
      refine sum_congr rfl fun i _ => ?_
      rw [mul_sum]
      exact sum_congr rfl fun _ _ => mul_left_comm _ _ _
    _ ≤ ∑ i ∈ J, a i * T := sum_le_sum fun i hi =>
      mul_le_mul_of_nonneg_left (hn i hi) (ha i hi)
    _ = _ := by rw [← sum_mul, ← sum_mul, ha', hf']

theorem scaled {q A : ℕ} (hq : 1 < q) (ha : 2 ≤ A) :
    ∀ᶠ t : ℕ in atTop,
      let M := t ^ exponent A 1
      ∀ (H : Band) (v : ℝ) (d : ℕ) (w : Nat.Primes → ℝ),
        H.carrier ⊆ Set.Icc (1/(t:ℝ)) t → 1 ≤ v →
        (∀ p, 0 ≤ w p) → (∀ p, w p ≤ log p.val / p.val) →
        (∀ s ∈ H.carrier, log q / d + 2*((t:ℝ)/M) ≤
          ∑' p : Nat.Primes, w p * (if |log p.val - log (Xval t M) + log s| ≤ log t / 2 then
            weight (log q) v (log p.val - log (Xval t M) + log s) else 0)) →
        ∃ (J : Finset ℤ) (a : ℤ → ℝ) (L C : ℤ → Band), (∑ i ∈ J, a i) = 1 ∧
          (∀ i ∈ J, 0 ≤ a i ∧ RegularL (t^A) (t^A) q (L i) (C i) ∧
            (L i).card = 1 ∧ (C i).card = 1) ∧
          ∀ s ∈ H.carrier, log q / d + (t:ℝ)/M <
            ∑ i ∈ J, a i * (C i).weight (s / Xval (t^A) (t^A)) w := by
  have hcast : Tendsto (fun t : ℕ => (t:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hlog := Real.tendsto_log_atTop.comp hcast
  filter_upwards [hcast.eventually (eventually_gt_atTop 1),
    hlog.eventually (eventually_ge_atTop 10),hlog.eventually (eventually_ge_atTop (3*log q)),
    hcast.eventually (eventually_ge_atTop ((2*104)^2))] with t ht h₁ h₂ h₃
  change 10 ≤ log t at h₁
  change 3*log q ≤ log t at h₂
  intro M H v d w hH hv hw hw' read
  let b := t^A
  have tbl : (t:ℝ) ≤ (b:ℝ) := by
    unfold b
    exact_mod_cast Nat.le_self_pow (show A ≠ 0 by omega) t
  have tl := log_le_log (zero_lt_one.trans ht) tbl
  have B : 1 < (q:ℝ) := by exact_mod_cast hq
  have ht0 : 0 < (t:ℝ) := zero_lt_one.trans ht
  have htn : 0 < t := by exact_mod_cast ht0
  have hM : 0 < (M:ℝ) := by unfold M; positivity
  have hm : (M:ℝ) ≤ (b:ℝ)^51 := by
    unfold b M
    rw [Nat.cast_pow,Nat.cast_pow,← pow_mul]
    exact pow_le_pow_right₀ ht.le (by unfold exponent; omega)
  have small : 1/(b:ℝ)^51 ≤ (t:ℝ)/M :=
    div_le_div₀ (by positivity) ht.le hM hm
  have eq : Xval t M = Xval b b := by simpa only [pow_one] using scale ha 1 t
  obtain ⟨J,a,L,C,one,reg,grid⟩ := physical (b := b) (R := log t/2)
    B (ht.trans_le tbl) hv (h₁.trans tl) (log_budget (by norm_num) (h₃.trans tbl))
    (by linarith) (by linarith) (h₂.trans tl)
  refine ⟨J,a,L,C,one,reg,?_⟩
  intro s hs
  obtain ⟨hl,hr⟩ := hH hs
  have hs0 := lt_of_lt_of_le (by positivity) hl
  have h := log_le_log (by positivity) hl
  rw [one_div,log_inv] at h
  have h' := abs_le.mpr ⟨h,log_le_log hs0 hr⟩
  have h₄ := grid w hw hw' s hs0 (by linarith)
  have r := read s hs
  rw [eq] at r
  change log q / d + (t:ℝ)/M < ∑ i ∈ J, a i * (C i).weight (s / Xval b b) w
  linarith only [small,r,h₄]

end FieldTarget.OrbitOneMix

namespace FieldTarget.OrbitGauss
open Real Filter OrbitRescale
open OAI.NumberTheory.ExtendedRiemannHypothesis.Primes

variable {G : Type} [Fintype G] {w : G → Nat.Primes → ℝ} {r : G → ℂ → ℂ}
  {d : ℕ} {ρ : ℂ}

theorem mixture {A : ℕ}
    (han : ∀ g, PrimeAnalytic (w g) (r g) d)
    (hreal : ∀ x : ℝ, 1 / 2 < x → x < 1 → 0 ≤ (∑ g, r g x).re)
    (ha : 2 ≤ A) (hcut : 1/2 + 51/(2*(exponent A 1 : ℝ)+100) < ρ.re)
    (hρ₁ : ρ.re < 1) (hpole : ∃ g, r g ρ ≠ 0) :
    ∃ g k, 0 < k ∧ ∀ q : ℕ, 1 < q → ∀ᶠ t : ℕ in atTop,
      let M := t ^ exponent A 1
      ∃ H, RegularH t M k H ∧ RegularH (t^A) (t^A) (k / exponent A 1) H ∧
        ∃ (J : Finset ℤ) (a : ℤ → ℝ) (L C : ℤ → Band), (∑ i ∈ J, a i) = 1 ∧
          (∀ i ∈ J, 0 ≤ a i ∧ RegularL (t^A) (t^A) q (L i) (C i) ∧
            (L i).card = 1 ∧ (C i).card = 1) ∧
          (∀ s ∈ H.carrier, log q / d + (t:ℝ)/M <
            ∑ i ∈ J, a i * (C i).weight (s / Xval (t^A) (t^A)) (w g)) ∧
          ∀ (S : Finset ℝ) (f : ℝ → ℝ), (∀ s ∈ S, s ∈ H.carrier) →
            (∀ s ∈ S, 0 ≤ f s) → (∑ s ∈ S, f s) = 1 →
            ∃ i ∈ J, log q / d + (t:ℝ)/M <
              ∑ s ∈ S, f s * (C i).weight (s / Xval (t^A) (t^A)) (w g) := by
  obtain ⟨g,k,hk,h⟩ := variance han hreal (pos ha) hcut hρ₁ hpole
  refine ⟨g,k,hk,fun q hq => ?_⟩
  filter_upwards [h q hq, OrbitOneMix.scaled hq ha, eventually_ge_atTop 1] with t h ht ht'
  obtain ⟨H,hH,v,hv,read⟩ := h
  have hp := physicalH ha (show 0 < 1 by decide) ht' hk hH
  rw [pow_one] at hp
  obtain ⟨J,a,L,C,one,reg,win⟩ := ht H v d (w g) hH.subset hv (han g).nonneg (han g).le read
  refine ⟨H,hH,hp,J,a,L,C,one,reg,win,fun S f hS hf hf' => ?_⟩
  exact OrbitOneMix.component (fun i s => (C i).weight (s / Xval (t^A) (t^A)) (w g))
    (fun i hi => (reg i hi).1) one hf hf' (fun s hs => win _ (hS s hs))

end FieldTarget.OrbitGauss

#print axioms FieldTarget.OrbitOneMix.component
#print axioms FieldTarget.OrbitOneMix.scaled
#print axioms FieldTarget.OrbitGauss.mixture
