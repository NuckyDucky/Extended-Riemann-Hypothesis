import GreenInsideUniform
import GreenPrimeGram

noncomputable section
namespace GreenInsideSupport
open PrimeHorn PrimeHorn.AllRanks FieldTarget GreenInsideChoice GreenInsideClasses
open OAI.NumberTheory.ExtendedRiemannHypothesis.Primes Filter Real
open GreenInsideTransfer (Test)

def width (J : ℕ) : ℝ := 1/(4*(2*(J:ℝ)+100))

theorem cell {u v : ℝ} {p : ℕ}
    (h : p ∈ GreenPrimeGram.indices (GreenWaveCell.s u v)) :
    u - log 2 < log p ∧ log p < v := by
  obtain ⟨k,hk,hp⟩ := Finset.mem_biUnion.mp h
  obtain ⟨hl,hr⟩ := Finset.mem_Ico.mp hk
  obtain ⟨ha,hb⟩ := Finset.mem_filter.mp hp
  have hc := Finset.mem_range.mp ha
  have hpos : 0 < (p:ℝ) := by exact_mod_cast (show 0 < p by omega)
  have he : exp u < 2 * (p:ℝ) := by
    apply (Nat.lt_floor_add_one (exp u)).trans_le
    exact_mod_cast (show ⌊exp u⌋₊ + 1 ≤ 2*p by omega)
  have hu := Real.log_lt_log (exp_pos u) he
  rw [log_exp, log_mul (by norm_num) hpos.ne'] at hu
  refine ⟨by linarith, (Real.log_lt_iff_lt_exp hpos).mpr ?_⟩
  exact Nat.lt_ceil.mp (show p < ⌈exp v⌉₊ by omega)

theorem support {b : ℕ} (hb : 4 ≤ b) (J : ℕ) {s : ℝ}
    (hs : s ∈ Set.Icc 0 (log b)) :
    let u := log (Xval b (b^J)) - s
    ∀ p ∈ GreenPrimeGram.indices (GreenWaveCell.s u ((1+width J)*u)),
      |log p - log (Xval b (b^J)) + s| ≤ log b/2 := by
  intro u p hp
  obtain ⟨hl,hr⟩ := cell hp
  have hb' : (2:ℝ)^2 ≤ b := by exact_mod_cast hb
  have hlog := Real.log_le_log (by norm_num) hb'
  rw [log_pow] at hlog
  norm_num at hlog
  have pos : (0:ℝ) < b := by linarith
  have hx : log (Xval b (b^J)) = (2*(J:ℝ)+100)*log b := by
    rw [Xval, Nat.cast_pow, Real.log_mul (by positivity) (by positivity),
      Real.log_pow, Real.log_pow, Real.log_pow]
    push_cast
    ring
  have hw : width J * u ≤ log b/4 := by
    apply le_trans (mul_le_mul_of_nonneg_left (sub_le_self _ hs.1)
      (show 0 ≤ width J by unfold width; positivity))
    rw [hx, width]
    have hn : 0 < 2*(J:ℝ)+100 := by positivity
    apply le_of_eq
    field_simp
  have hn := Real.log_nonneg (show (1:ℝ) ≤ b by linarith)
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
            |log p - log (Xval b (b^J)) + s| ≤ log b/2 := by
  obtain ⟨κ,hk,hk',h⟩ := GreenInsideUniform.forced P bad
  refine ⟨κ,hk,hk',fun J => ?_⟩
  filter_upwards [h (width J) (by unfold width; positivity),
    (tendsto_pow_atTop_atTop_of_one_lt (by decide : 1 < (2:ℕ))).eventually
      (eventually_ge_atTop 4)] with t ht h4
  intro q hq b s hs
  exact ⟨ht q hq J s hs, support (h4.trans (Nat.pow_le_pow_left hq t)) J hs⟩

#print axioms cell
#print axioms support
#print axioms forced
end GreenInsideSupport
