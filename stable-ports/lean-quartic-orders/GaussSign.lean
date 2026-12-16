/- Adapted for Lean 4.19 from DrMurphyIsIn/real-dirichlet-dbn-lean v1.0.0,
   lean/gauss/GaussSign.lean, Apache-2.0. See murphy-license/LICENSE and murphy-license/UPSTREAM-NOTICE.md.
   Local changes to imports, theorem selection and version-specific proofs. -/
import Mathlib.Analysis.Fourier.ZMod
import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
import Mathlib.NumberTheory.DirichletCharacter.GaussSum
import Mathlib.NumberTheory.LegendreSymbol.JacobiSymbol
import Mathlib.Tactic.NormNum.LegendreSymbol
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.Ring
import Mathlib.NumberTheory.LSeries.DirichletContinuation
import Mathlib.NumberTheory.ModularForms.JacobiTheta.TwoVariable
import Mathlib.NumberTheory.LegendreSymbol.QuadraticReciprocity
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import GaussTwo
import MurphyOddStep

/-! Gauss's sign theorem, stage S3c: **every real primitive Dirichlet character has root number 1.**

Strong induction on the level `N`, peeling one odd prime `p ∥ N` at a time
(`χ = χ_p · χ'` by CRT, `χ_p` the Legendre character), carrying the invariant

`K(χ)`:  `χ(ℓ) = (D/ℓ)` for every odd prime `ℓ ∤ N`,  `D = χ(−1)·N`,

so that the twist `χ_p(N/p) χ'(p) = (χ'(−1)/p)` is computed without further reciprocity
(quadratic reciprocity enters only in proving `K` for the Legendre factor).  Base: levels
`1, 4, 8` (`1`, `χ₋₄`, `χ₈`, `χ₋₈`); levels `2` and `2^e`, `e ≥ 4`, and odd `p² ∣ N` admit no real
primitive character.  conjecture1_proved = False. -/

open Real Complex ZMod

namespace DBN.Gen

-- The common odd-conductor step and its Kronecker invariant are in MurphyOddStep.
theorem K_chiM4 : Kprop chiM4 := by
  intro ℓ _ h2 _
  rw [sgnD_of_not_even chiM4_odd.not_even, Nat.cast_ofNat, legendre_four h2,
    legendreSym.at_neg_one h2, chiM4_apply]

theorem K_chi8 : Kprop chi8 := by
  intro ℓ _ h2 _
  rw [sgnD_of_even chi8_even, Nat.cast_ofNat, show (1 : ℤ) * 8 = 2 * 4 by norm_num,
    legendre_four h2, legendreSym.at_two h2, chi8_apply]

theorem K_chiM8 : Kprop chiM8 := by
  intro ℓ _ h2 _
  rw [sgnD_of_not_even chiM8_odd.not_even, Nat.cast_ofNat, show (-1 : ℤ) * 8 = -2 * 4 by norm_num,
    legendre_four h2, legendreSym.at_neg_two h2, chiM8_apply]

/-- **Main induction.** -/
theorem gauss_sign_aux (N : ℕ) : ∀ [NeZero N] (χ : DirichletCharacter ℂ N), χ.IsPrimitive →
    (∀ n : ℕ, (χ n).im = 0) → DirichletCharacter.rootNumber χ = 1 ∧ Kprop χ := by
  induction N using Nat.strong_induction_on with
  | _ N ih =>
  intro _ χ hprim hreal
  by_cases hodd : ∃ p, p.Prime ∧ p ≠ 2 ∧ p ∣ N
  · obtain ⟨p, hpp, hp2, hpN⟩ := hodd
    have : Fact p.Prime := ⟨hpp⟩
    obtain ⟨a, M, hpM, hN⟩ := Nat.exists_eq_pow_mul_and_not_dvd (NeZero.ne N) p hpp.ne_one
    have hM0 : M ≠ 0 := by rintro rfl; rw [mul_zero] at hN; exact NeZero.ne N hN
    have : NeZero M := ⟨hM0⟩
    have hcop : (p ^ a).Coprime M :=
      Nat.Coprime.pow_left a ((Nat.Prime.coprime_iff_not_dvd hpp).mpr hpM)
    rcases (by omega : a = 0 ∨ a = 1 ∨ 2 ≤ a) with ha | ha | ha
    · subst ha; rw [pow_zero, one_mul] at hN; subst hN; exact absurd hpN hpM
    · subst ha; rw [pow_one] at hN hcop; subst hN
      have hlt : M < p * M := by
        have := hpp.two_le; nlinarith [Nat.pos_of_ne_zero hM0]
      exact sign_step hp2 hcop χ hprim hreal
        (ih M hlt (comp2 hcop χ) (comp2_isPrimitive hcop χ hprim) (comp_real hcop χ hreal).2)
    · exfalso; subst hN
      have : NeZero (p ^ a) := ⟨pow_ne_zero _ hpp.ne_zero⟩
      exact not_isPrimitive_odd_pow hpp.one_lt (Nat.odd_iff.mp (hpp.odd_of_ne_two hp2)) ha
        (comp1 hcop χ) (comp_real hcop χ hreal).1 (comp1_isPrimitive hcop χ hprim)
  · push_neg at hodd
    obtain ⟨k, hk⟩ : ∃ k, N = 2 ^ k := ⟨_, Nat.eq_prime_pow_of_unique_prime_dvd (NeZero.ne N)
      fun hd hdN ↦ by by_contra h2; exact hodd _ hd h2 hdN⟩
    rcases k with _ | _ | _ | _ | k
    · rw [pow_zero] at hk; subst hk
      exact ⟨DirichletCharacter.rootNumber_modOne χ, K_level_one χ⟩
    · rw [pow_one] at hk; subst hk; exact absurd hprim (not_isPrimitive_mod_two χ)
    · norm_num at hk; subst hk
      have hχ1 : χ ≠ 1 := by
        intro h1
        have := (DirichletCharacter.isPrimitive_def χ).mp hprim
        rw [h1, DirichletCharacter.conductor_one] at this
        norm_num at this
      rw [eq_chiM4 χ hχ1 hreal]; exact ⟨rootNumber_chiM4, K_chiM4⟩
    · norm_num at hk; subst hk
      rcases eq_chi8_or χ hprim hreal with h | h <;> subst h
      · exact ⟨rootNumber_chi8, K_chi8⟩
      · exact ⟨rootNumber_chiM8, K_chiM8⟩
    · exfalso; subst hk
      exact not_isPrimitive_two_pow (by omega) χ hreal hprim

/-- **Gauss's sign theorem.**  Every real primitive Dirichlet character has root number `1`:
`τ(χ) = √N` (`χ` even) and `τ(χ) = i√N` (`χ` odd). -/
theorem rootNumber_eq_one_of_real_primitive {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N)
    (hprim : χ.IsPrimitive) (hreal : ∀ n : ℕ, (χ n).im = 0) :
    DirichletCharacter.rootNumber χ = 1 :=
  (gauss_sign_aux N χ hprim hreal).1


end DBN.Gen
