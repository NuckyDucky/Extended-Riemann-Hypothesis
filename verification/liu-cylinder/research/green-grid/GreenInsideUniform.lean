import GreenInsideTransfer

noncomputable section
namespace GreenInsideUniform
open PrimeHorn PrimeHorn.AllRanks FieldTarget GreenInsideChoice GreenInsideClasses
open OAI.NumberTheory.ExtendedRiemannHypothesis.Primes Filter Real
open GreenInsideTransfer (Test)

theorem forced (P : PlaceChoices) (bad : ¬ CofinalGreenRankArea P) :
    ∃ κ : ℝ, 0 < κ ∧ κ < 1/2 ∧ ∀ δ : ℝ, 0 < δ →
      ∀ᶠ t : ℕ in atTop, ∀ q : ℕ, 2 ≤ q → ∀ J : ℕ,
        ∀ s ∈ Set.Icc (0:ℝ) (log (q^t : ℕ)),
          Test P κ δ (log (Xval (q^t) ((q^t)^J)) - s) := by
  obtain ⟨κ,hk,hk',h⟩ := GreenInsideTransfer.forced P bad
  refine ⟨κ,hk,hk',fun δ hd => ?_⟩
  obtain ⟨T,hT⟩ := h δ hd
  have grow : Tendsto (fun t : ℕ => log ((2:ℕ)^t : ℕ)) atTop atTop :=
    tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop.comp
      (tendsto_pow_atTop_atTop_of_one_lt (by decide : 1 < (2:ℕ))))
  filter_upwards [grow.eventually (eventually_ge_atTop T)] with t ht
  intro q hq J s hs
  apply hT
  let b := q^t
  have hb : (1:ℝ) ≤ b := by exact_mod_cast Nat.one_le_pow t q (by omega)
  have hp : (0:ℝ) < b := by linarith
  have low : T ≤ log b := le_trans ht (Real.log_le_log (by positivity)
    (by exact_mod_cast Nat.pow_le_pow_left hq t))
  change T ≤ log (Xval b (b^J)) - s
  rw [Xval, Nat.cast_pow, Real.log_mul (by positivity) (by positivity),
    Real.log_pow, Real.log_pow, Real.log_pow]
  have hn := Real.log_nonneg hb
  have hs' : s ≤ log b := hs.2
  norm_num
  linarith [show 0 ≤ (J:ℝ) * log b by positivity]

#print axioms forced
end GreenInsideUniform
