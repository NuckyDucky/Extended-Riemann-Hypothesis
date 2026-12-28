import OrbitContext
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# The five-unit cap and a sufficient finite threshold for any target

The costs and normalization follow OpenAI math, revision
0a7d702ba75db81ba09de7600adeefcd637588c1, Apache-2.0,
Activation/Theorem, Activation/High/ScheduleProof and DigitSum/Carry.
The final realization uses the archived OrbitContext and AxisLedger.
-/

noncomputable section
namespace PrimeOrb.Budget

open Real NumberField Filter
open OAI.NumberTheory.Transcendence.Tensor (Plane)
open OAI.NumberTheory.ExtendedRiemannHypothesis
open Primes DigitSum
open FieldTarget.OrbitContext (fee)

set_option linter.concreteInstances false
set_option maxRecDepth 5500
set_option maxHeartbeats 1050000

variable {K : Type} [Field K] [NumberField K] {Q : DigitPrime K}
  {sa : ScaleParams} {s : Scale Q.q sa}
  {H : ColdPrice K} {J : ColdPrice (ZMod Q.q)}
  {n C D : ℕ} {T : ℝ}

section Arithmetic

/-- The schedule prices are already divided by the number of lanes.
The two remote stages retain their actual exponential allowances. -/
theorem three_stages {start seed pool grid r : ℝ} {k m : ℕ}
    (first : seed ≤ start + 1)
    (second : pool ≤ seed + k * (9 * exp (-r / 2)))
    (middle_cost : (k : ℝ) * (9 * exp (-r / 2)) ≤ 1)
    (third : grid ≤ pool + (m : ℝ)^3 * (9 * exp (-(8 * log m) / 2)))
    (last_cost : (m : ℝ)^3 * (9 * exp (-(8 * log m) / 2)) ≤ 1) :
    grid ≤ start + 3 := by
  linarith only [first, second, middle_cost, third, last_cost]

variable {E ι : Type} [Finite E] [Fintype ι] [NeZero n]
  {V : View Plane E} {a : ι → Low Q E} {y : Fin n → E → 𝓞 K}

/-- Installation and extraction use total prices. The old lowering
allowance does not contribute an additional summand. -/
theorem gain_cap {low high ε : ℝ}
    (install : low ≤ H.center V + charge a + n)
    (schedule : high ≤ low + 3 * (n : ℝ))
    (extract : J.center (V.withFinal a y) ≤ high + n * ε) :
    gain H J V a y ≤ 1 + 3 + ε := by
  have hn : 0 < (n : ℝ) := by exact_mod_cast NeZero.pos n
  rw [gain, div_le_iff₀ hn]
  linear_combination install + schedule + extract

/-- Apply the normalized schedule to the raw prices at its endpoints.
Taking the extraction tolerance to be one yields the published cap. -/
theorem five {low high : ℝ}
    (install : low ≤ H.center V + charge a + n)
    (schedule : high / n ≤ low / n + 3)
    (extract : J.center (V.withFinal a y) ≤ high + (n : ℝ) * 1) :
    gain H J V a y ≤ 5 := by
  have hn : 0 < (n : ℝ) := by exact_mod_cast NeZero.pos n
  rw [div_le_iff₀ hn, add_mul, div_mul_cancel₀ _ hn.ne'] at schedule
  exact (gain_cap (H := H) (J := J) (V := V) (a := a) (y := y)
    install schedule extract).trans (by norm_num)

/-- The intermediate pool and seed prices are per lane. Only the two
endpoint prices need conversion to and from total cost. -/
theorem staged_five {low high seed pool r : ℝ} {k m : ℕ}
    (install : low ≤ H.center V + charge a + n)
    (first : seed ≤ low / n + 1)
    (second : pool ≤ seed + k * (9 * exp (-r / 2)))
    (middle_cost : (k : ℝ) * (9 * exp (-r / 2)) ≤ 1)
    (third : high / n ≤ pool + (m : ℝ)^3 * (9 * exp (-(8 * log m) / 2)))
    (last_cost : (m : ℝ)^3 * (9 * exp (-(8 * log m) / 2)) ≤ 1)
    (extract : J.center (V.withFinal a y) ≤ high + (n : ℝ) * 1) :
    gain H J V a y ≤ 5 :=
  five (H := H) (J := J) (V := V) (a := a) (y := y) install
    (three_stages first second middle_cost third last_cost) extract

end Arithmetic

/-- A sufficient root even for a negative discriminant, since the
real square root satisfies x ≤ (√x)^2 for every real x. -/
def threshold (a d B T : ℝ) : ℝ :=
  (d + √(d^2 + 4*a*(B + T + a))) / (2*a)

/-- The strict floor loss gives strict surplus even at the threshold. -/
theorem floor_margin {a d B u : ℝ} (ha : 0 < a)
    (hu : threshold a d B T ≤ u) :
    T < a * (⌊u^2⌋₊ : ℝ) - d*u - B := by
  let Δ := d^2 + 4*a*(B + T + a)
  have hroot : √Δ ≤ 2*a*u - d := by
    unfold threshold at hu
    rw [div_le_iff₀ (by positivity)] at hu
    dsimp [Δ]
    linarith only [hu]
  have hs : Δ ≤ (2*a*u - d)^2 := by
    calc
      Δ ≤ (√Δ)^2 := by rw [Real.sq_sqrt']; exact le_max_left _ _
      _ ≤ (2*a*u - d)^2 := pow_le_pow_left₀ (sqrt_nonneg _) hroot 2
  have hquad : 0 ≤ a*u^2 - d*u - (B + T + a) := by
    refine nonneg_of_mul_nonneg_right ?_ (show 0 < 4*a by positivity)
    dsimp [Δ] at hs
    linear_combination hs
  have hf := mul_lt_mul_of_pos_left (Nat.lt_floor_add_one (u^2)) ha
  linarith only [hquad, hf]

/-- Constant paid for the terminal credit, the frame error and the carry.
One log 3 is for the three shares and the other is for box counting. -/
def loss (Q : DigitPrime K) (D : ℕ) : ℝ :=
  2 * (2 * (D : ℝ) + log Q.q) + log Q.q +
    Module.finrank ℚ K * (2 + 2 * Q.C + 2 * log 3 + log 2)

def cutoff (Q : DigitPrime K) (D : ℕ) (T : ℝ) : ℝ :=
  threshold (apertureMass * log Q.q / 100) (Module.finrank ℚ K) (loss Q D) T

/-- Only the threshold is eventual here. This does not require the
scale filter to contain arbitrarily large samples. -/
theorem eventually_cutoff (Q : DigitPrime K) (sa : ScaleParams) (D : ℕ) (T : ℝ) :
    ∀ᶠ s in Scale.large Q.q sa, cutoff Q D T ≤ slack s.m := by
  have ht : Tendsto (fun s : Scale Q.q sa => slack s.m) (Scale.large Q.q sa) atTop :=
    tendsto_sqrt_atTop.comp
      (tendsto_sqrt_atTop.comp (tendsto_log_atTop.comp Scale.tendsto_m_real))
  exact ht.eventually (eventually_ge_atTop _)

/-- The extra digits are exactly the floor of the square of the slack. -/
theorem extra_margin {m : ℕ} (h : cutoff Q D T ≤ slack m) :
    T < apertureMass * log Q.q / 100 * extra m -
      Module.finrank ℚ K * slack m - loss Q D := by
  have ha : 0 < apertureMass * log Q.q / 100 :=
    div_pos (mul_pos apertureMass_pos (log_q_pos Q)) (by norm_num)
  have he : ⌊(slack m)^2⌋₊ = extra m := by
    rw [slack, Real.sq_sqrt (sqrt_nonneg _), extra]
  unfold cutoff at h
  have h' := floor_margin ha h
  rw [he] at h'
  exact h'

/-- The replacement box takes the maximum of the two width contributions.
AxisRadix quantifies the rebate relative to the original sum. -/
theorem carry_cost (Q : DigitPrime K) (s : Scale Q.q sa) :
    fee Q s ≤ Module.finrank ℚ K *
      (slack s.m + (2 + 2 * Q.C + 2 * log 3 + log 2)) := by
  have hbox : fee Q s ≤ Module.finrank ℚ K *
      (slack s.m + FieldTarget.AxisLedger.carryOverhead Q + log 3) :=
    log_card_widthBox_le K (FieldTarget.AxisLedger.carryWidth_nonneg Q s.m)
  obtain ⟨he, hp⟩ := FieldTarget.AxisRadix.rebate Q (log 3) (log_nonneg (by norm_num))
  refine hbox.trans (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _))
  unfold FieldTarget.AxisLedger.carryOverhead
  linarith only [he, hp]

/-- Choose the frame before any lane count. Its mass tolerance is 1/N.
The N-dependent read cancels, leaving one log q of error per lane. -/
theorem frame_margin (s : Scale Q.q sa) (h : cutoff Q D T ≤ slack s.m) :
    ∃ r : ReadFrame, r.Good ∧
      T < quota Q s D s.N - s.N * log Q.q * r.F.mass - fee Q s := by
  have hN : (0 : ℝ) < s.N := by exact_mod_cast s.m_pos.trans_le s.m_le_N
  obtain ⟨r, hr, hm⟩ := ReadFrame.exists_good (one_div_pos.mpr hN)
  refine ⟨r, hr, ?_⟩
  rw [← sub_le_iff_le_add', le_div_iff₀ hN] at hm
  have hq := log_q_pos Q
  refine (extra_margin h).trans_le ?_
  rw [quota, credit_end, penalty, loss]
  linear_combination log Q.q * hm + carry_cost Q s

/-- The terminal ledger and width hypotheses concern this scale and the
chosen frame. The conclusion keeps the given positive lane count. -/
theorem realize [NeZero n] {r : ReadFrame}
    (hr : r.Good) (hC : D + 3 ≤ C)
    (hy : outputWidth Q s.m ≤ s.m * Q.c + C * √(log s.m))
    (hm : T < quota Q s D s.N - s.N * log Q.q * r.F.mass - fee Q s)
    (full : Attainable Q s H J D r n s.N) :
    ∃ (E : Type) (_ : Finite E) (_ : Nonempty E) (ι : Type) (_ : Fintype ι)
      (V : View Plane E) (a : ι → Low Q E) (y : Fin n → E → 𝓞 K),
      Admissible Q s C V a y ∧ T < gain H J V a y := by
  obtain ⟨E, _, _, ι, _, V, a, y, w, p⟩ := full
  have hpay : quota Q s D s.N - s.N * log Q.q * r.F.mass - fee Q s +
      fee Q s + s.N * log Q.q * r.F.mass ≤ quota Q s D s.N := by
    simp only [sub_add_cancel, le_refl]
  obtain ⟨W, adm, hg⟩ := (FieldTarget.OrbitContext.of_progress p hr hC hy hpay).realize
  exact ⟨_, inferInstance, inferInstance, ι, inferInstance, W, _, _, adm, hm.trans_le hg⟩

/-- At the explicit threshold for six, the same admissible tuple cannot
obey all three arithmetic price estimates. The full-precision supplier
may select its positive lane count after seeing the good frame. -/
theorem six_against_five (h : cutoff Q D 6 ≤ slack s.m) (hC : D + 3 ≤ C)
    (hy : outputWidth Q s.m ≤ s.m * Q.c + C * √(log s.m))
    (full : ∀ r : ReadFrame, r.Good →
      ∃ (n : ℕ) (_ : NeZero n), Attainable Q s H J D r n s.N)
    (upper : ∀ {E : Type} [Finite E] [Nonempty E] {ι : Type} [Fintype ι]
      {n : ℕ} [NeZero n] {V : View Plane E} {a : ι → Low Q E} {y : Fin n → E → 𝓞 K},
      Admissible Q s C V a y →
      ∃ low high : ℝ, low ≤ H.center V + charge a + n ∧
        high / n ≤ low / n + 3 ∧ J.center (V.withFinal a y) ≤ high + (n : ℝ) * 1) :
    False := by
  obtain ⟨r, hr, hm⟩ := frame_margin s h
  obtain ⟨n, _, hn⟩ := full r hr
  obtain ⟨E, _, _, ι, _, V, a, y, adm, hg⟩ := realize hr hC hy hm hn
  obtain ⟨_, _, hl, hh, he⟩ := upper adm
  have cap := five (H := H) (J := J) (a := a) (y := y) (V := V) hl hh he
  exact (show ¬ (6 : ℝ) < 5 by norm_num) (hg.trans_le cap)

#print axioms three_stages
#print axioms gain_cap
#print axioms five
#print axioms staged_five
#print axioms floor_margin
#print axioms eventually_cutoff
#print axioms extra_margin
#print axioms carry_cost
#print axioms frame_margin
#print axioms realize
#print axioms six_against_five

end PrimeOrb.Budget
