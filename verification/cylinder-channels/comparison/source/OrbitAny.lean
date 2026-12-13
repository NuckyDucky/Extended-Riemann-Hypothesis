import OrbitDenseRound
import OrbitZero

/-!
# Rounding with no lower cutoff on the exponent

AllExponents is the rounding implication of OpenAI math, Primes.Round.Statement
(0a7d702ba75db81ba09de7600adeefcd637588c1, Apache-2.0) without its
exponent hypothesis. The large base may depend on the exponent.
The finite theorem also permits varying the exponent with the base.
-/
namespace FieldTarget.OrbitAny
open Real Filter
open OAI.NumberTheory.ExtendedRiemannHypothesis.Primes

def AtScale (q b m : ℕ) : Prop :=
  ∀ (H : Band) (d : ℕ) (w : Nat.Primes → ℝ),
    H.carrier ⊆ Set.Icc (1 / (b : ℝ)) b →
    (∀ p, 0 ≤ w p) → (∀ p, w p ≤ log p.val / p.val) →
    Smoothed b m q H d w →
    ∃ L core, RegularL b m q L core ∧ BandExcess b m q H core d w

def AllExponents : Prop :=
  ∀ q J : ℕ, 1 < q → ∀ᶠ b : ℕ in atTop, AtScale q b (b^J)

theorem finite {q b J : ℕ} (hq : 2 ≤ q) (hJ : 1 ≤ J)
    (hb : 1 < (b:ℝ)) (hw : 4 * log q ≤ log b) (hbig : 10 ≤ log b)
    (hj : (2 * (1000 * (J:ℝ)))^2 ≤ b) : AtScale q b (b^J) := by
  let m := b^J
  have h : OrbitDenseRates.Bounds q b m (Xval b m/(b:ℝ)^2) (Xval b m*(b:ℝ)^2)
      ((m^2*b^60:ℕ):ℝ) (1/((m:ℝ)^32*b^66)) ((m:ℝ)*b^26) (OrbitDenseRound.price b m) := by
    unfold Xval OrbitDenseRound.price m
    push_cast
    exact OrbitDenseRates.of_size (by exact_mod_cast hq) hJ hb hw hbig hj
  intro H d w hH hw hw' hsm
  obtain ⟨W,hW,hlip,hprob,hread⟩ := hsm
  obtain ⟨L,core,hreg,_,_,_,hcap⟩ := OrbitDenseRound.capture hq h W hW hlip hprob w hw hw'
  refine ⟨L,core,hreg,fun s hs => ?_⟩
  have hs' := (hread s hs).trans (hcap s (hH hs))
  have sl := h.slack
  dsimp [m] at hs' sl
  linarith only [hs',sl]

/-- One threshold in b suffices for all J subject to the displayed size inequality. -/
theorem simultaneous {q : ℕ} (hq : 2 ≤ q) :
    ∀ᶠ b : ℕ in atTop, ∀ J : ℕ, (2 * (1000 * (J:ℝ)))^2 ≤ b → AtScale q b (b^J) := by
  have hcast : Tendsto (fun b : ℕ => (b:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hlog := Real.tendsto_log_atTop.comp hcast
  filter_upwards [hcast.eventually (eventually_gt_atTop 1),
    hlog.eventually (eventually_ge_atTop (4*log q)), hlog.eventually (eventually_ge_atTop 10),
    OrbitZero.rounded hq] with b hb hw hbig hz
  intro J hj
  rcases Nat.eq_zero_or_pos J with rfl|hJ
  · rw [pow_zero]
    exact hz
  · exact finite hq hJ hb hw hbig hj

theorem rounded : AllExponents := by
  intro q J hq
  have hcast : Tendsto (fun b : ℕ => (b:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  filter_upwards [simultaneous hq,
    hcast.eventually (eventually_ge_atTop ((2 * (1000*(J:ℝ)))^2))] with b h hj
  exact h J hj

end FieldTarget.OrbitAny

#print axioms FieldTarget.OrbitAny.finite
#print axioms FieldTarget.OrbitAny.simultaneous
#print axioms FieldTarget.OrbitAny.rounded
