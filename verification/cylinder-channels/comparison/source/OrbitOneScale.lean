import OrbitOneRead
import OrbitRescale
import OrbitRates
import Batteries.Tactic.OpenPrivate

/-!
# Finite weighted shifts at physical exponent one

Use the specific variance retained by the Gaussian reading in
OrbitGaussUniform. The abstract Smoothed interface alone forgets it.
The full transported margin t/M remains after the trim.
-/
namespace FieldTarget.OrbitOneRead
open Real Filter OrbitRescale
open OAI.NumberTheory.ExtendedRiemannHypothesis.Primes
open OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Gaussian
open private log_budget from OrbitRates

theorem scaled {q A : ℕ} (hq : 1 < q) (ha : 2 ≤ A) :
    ∀ᶠ t : ℕ in atTop,
      let M := t ^ exponent A 1
      ∀ (H : Band) (v : ℝ) (d : ℕ) (w : Nat.Primes → ℝ),
        H.carrier ⊆ Set.Icc (1/(t:ℝ)) t → 1 ≤ v →
        (∀ p, 0 ≤ w p) → (∀ p, w p ≤ log p.val / p.val) →
        (∀ s ∈ H.carrier, log q / d + 2*((t:ℝ)/M) ≤
          ∑' p : Nat.Primes, w p * (if |log p.val - log (Xval t M) + log s| ≤ log t / 2 then
            weight (log q) v (log p.val - log (Xval t M) + log s) else 0)) →
        ∀ (S : Finset ℝ) (a : ℝ → ℝ), (∀ s ∈ S, s ∈ H.carrier) →
          (∀ s ∈ S, 0 ≤ a s) → (∑ s ∈ S, a s) = 1 →
          ∃ L C : Band, RegularL (t^A) (t^A) q L C ∧ L.card = 1 ∧ C.card = 1 ∧
            log q / d + (t:ℝ)/M < ∑ s ∈ S, a s * C.weight (s / Xval (t^A) (t^A)) w := by
  have hcast : Tendsto (fun t : ℕ => (t:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hlog := Real.tendsto_log_atTop.comp hcast
  filter_upwards [hcast.eventually (eventually_gt_atTop 1),
    hlog.eventually (eventually_ge_atTop 10),hlog.eventually (eventually_ge_atTop (2*log q)),
    hcast.eventually (eventually_ge_atTop ((2*104)^2))] with t ht h₁ h₂ h₃
  change 10 ≤ log t at h₁
  change 2*log q ≤ log t at h₂
  intro M H v d w hH hv hw hw' read S a hS hn he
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
  refine physical (b := b) (R := log t/2) B (ht.trans_le tbl) hv (h₁.trans tl)
    (log_budget (by norm_num) (h₃.trans tbl)) (by linarith) (by positivity)
    S a hn he ?_ w hw hw' ?_
  · intro s hs
    obtain ⟨hl,hr⟩ := hH (hS s hs)
    have hs0 := lt_of_lt_of_le (by positivity) hl
    have h := log_le_log (by positivity) hl
    rw [one_div,log_inv] at h
    have h' := abs_le.mpr ⟨h,log_le_log hs0 hr⟩
    exact ⟨hs0,by linarith⟩
  · intro s hs
    have h := read s (hS s hs)
    rw [eq] at h
    exact le_trans (by linarith only [small]) h

end FieldTarget.OrbitOneRead

#print axioms FieldTarget.OrbitOneRead.scaled


