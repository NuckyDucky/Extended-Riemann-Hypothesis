import GreenInsideSupport

noncomputable section
namespace GreenInsideInner
open PrimeHorn PrimeHorn.AllRanks FieldTarget GreenInsideChoice GreenInsideClasses
open OAI.NumberTheory.ExtendedRiemannHypothesis.Primes Filter Real
open GreenInsideTransfer (Test)

def width (J : ℕ) : ℝ := 1/(16*(2*(J:ℝ)+100))

theorem support {b : ℕ} (hb : 2^16 ≤ b) (J : ℕ) {s : ℝ}
    (hs : s ∈ Set.Icc 0 (log b)) :
    let u := log (Xval b (b^J)) - s
    ∀ p ∈ GreenPrimeGram.indices (GreenWaveCell.s u ((1+width J)*u)),
      |log p - log (Xval b (b^J)) + s| ≤ (log b/8)/2 := by
  intro u p hp
  obtain ⟨hl,hr⟩ := GreenInsideSupport.cell hp
  have hb' : (2:ℝ)^16 ≤ b := by exact_mod_cast hb
  have hlog := Real.log_le_log (by norm_num) hb'
  rw [log_pow] at hlog
  norm_num at hlog
  have pos : (0:ℝ) < b := by linarith
  have hx : log (Xval b (b^J)) = (2*(J:ℝ)+100)*log b := by
    rw [Xval, Nat.cast_pow, Real.log_mul (by positivity) (by positivity),
      Real.log_pow, Real.log_pow, Real.log_pow]
    push_cast
    ring
  have hw : width J * u ≤ log b/16 := by
    apply le_trans (mul_le_mul_of_nonneg_left (sub_le_self _ hs.1)
      (show 0 ≤ width J by unfold width; positivity))
    rw [hx, width]
    have hn : 0 < 2*(J:ℝ)+100 := by positivity
    apply le_of_eq
    field_simp

  dsimp [u] at hl hr hw
  rw [abs_le]
  constructor <;> linarith

theorem forced (P : PlaceChoices) (bad : ¬ CofinalGreenRankArea P) :
    ∃ κ : ℝ, 0 < κ ∧ κ < 1/2 ∧ ∀ J : ℕ,
      ∀ᶠ t : ℕ in atTop, ∀ q : ℕ, 2 ≤ q →
        let b := q^t
        ∀ s ∈ Set.Icc (0:ℝ) (log b),
          let u := log (Xval b (b^J)) - s
          Test P κ (width J) u ∧
          ∀ p ∈ GreenPrimeGram.indices (GreenWaveCell.s u ((1+width J)*u)),
            |log p - log (Xval b (b^J)) + s| ≤ (log b/8)/2 := by
  obtain ⟨κ,hk,hk',h⟩ := GreenInsideUniform.forced P bad
  refine ⟨κ,hk,hk',fun J => ?_⟩
  filter_upwards [h (width J) (by unfold width; positivity),
    (tendsto_pow_atTop_atTop_of_one_lt (by decide : 1 < (2:ℕ))).eventually
      (eventually_ge_atTop (2^16))] with t ht h16
  intro q hq b s hs
  exact ⟨ht q hq J s hs, support (h16.trans (Nat.pow_le_pow_left hq t)) J hs⟩


#print axioms support
#print axioms forced
end GreenInsideInner

