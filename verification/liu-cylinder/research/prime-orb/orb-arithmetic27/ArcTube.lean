import OrbAnySpan
import OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Low.Final

/-!
## Keep the actual radius of the tag furnished by each low sensor
Adapted from OpenAI math Activation/Low/Final, revision
0a7d702ba75db81ba09de7600adeefcd637588c1, Apache-2.0.
-/
noncomputable section
namespace OrbArithmetic.Points
open Filter Real NumberField FieldTarget
open OAI.NumberTheory.Transcendence.Tensor
open OAI.NumberTheory.ExtendedRiemannHypothesis
open Primes Activation Activation.High Activation.Extraction Activation.LowSensors
open OrbArithmetic.Windows
open scoped Topology Classical
set_option linter.concreteInstances false
set_option maxRecDepth 6000
set_option maxHeartbeats 950000
open OAI.NumberTheory.Transcendence.Arith
open Momentum Set IsLocalRing
variable {K L : Type} [Field K] [NumberField K] {q : ℕ} {P : ScaleParams}

def Tube (ρ : ℝ) (s : Scale q P) (g : Gal(K/ℚ)) (V : View Plane L)
    (S : Sensors (𝓞 K) L) (z : L → 𝓞 K) : Prop :=
  ∀ T : Sensors (𝓞 K) L, (∀ ⦃w t⦄, S.Has w t → T.Has w t) →
    ∀ v : FinPlace K, IsFrob v g → s.m < v.resPrime.val →
      ∀ x > (0 : ℝ), x * v.resPrime.val ∈ s.core.carrier →
        ((T.map v.toWhole).bose V).VTag v.resPrime.val s.m (v.toWhole ∘ z)
          (fun f => ∀ y : Plane, 0 < y 0 → |log (y 0) - log x| ≤ ρ → 3 / 4 * y 0 ≤ f y)

lemma tube_eligible {s : Scale q P} {g : Gal(K/ℚ)} {V : View Plane L}
    {S : Sensors (𝓞 K) L} {z : L → 𝓞 K} {ρ : ℝ} (hp : 0 < ρ)
    (h : Tube ρ s g V S z) : Eligible s g V S z :=
  fun T ht => ⟨ρ,hp,h T ht⟩

/-- Tag-m certificate by transfer (r:eligible). -/
theorem tube (tr : Transfer.Theorem)
    {K : Type} [Field K] [NumberField K]
    {Q : DigitPrime K} {sa : ScaleParams} {s : Scale Q.q sa}
    {E ι : Type} [Finite E] [Fintype ι] {n C : ℕ}
    {V : View Plane E} {lows : ι → Low Q E} {y : Fin n → E → 𝓞 K}
    (ha : Admissible Q s C V lows y)
    {S : Sensors (𝓞 K) E} {ρ : ℝ}
    (hr : ∀ i, Reaches S (lows i) ρ)
    (h : Gal(K/ℚ)) (j : Fin n) :
    Tube ρ s h⁻¹ V S (h • y j) := by
  intro T hT v hf hv x hx hℓ
  -- Compact target strip: horizontal coordinate log-close to x
  let I := Icc (exp (log x - ρ)) (exp (log x + ρ))
  let D := Momentum.s ⁻¹' ((fun μ : ℝ => (μ : EReal)) '' I)
  have hc : IsCompact D :=
    ((isCompact_Icc.image continuous_coe_real_ereal).isClosed.preimage continuous_s).isCompact
  let μ (P : Momentum) := P.s.toReal
  have hs : ∀ P ∈ D, P.s = μ P ∧ 0 < μ P ∧ |log (μ P) - log x| ≤ ρ := by
    rintro P ⟨u, hu, e⟩
    unfold μ
    rw [← e, EReal.toReal_coe]
    exact ⟨rfl, mem_log_Icc.mp hu⟩
  have cμ : ContinuousOn μ D := by
    refine EReal.continuousOn_toReal.comp continuous_s.continuousOn ?_
    rintro P ⟨u, -, e⟩
    rw [← e]
    simp
  -- Transfer with gap μ · 3/4
  let gap := fun P => μ P * (3 / 4)
  have hgap (P) (hP : P ∈ D) : 0 < gap P := mul_pos (hs P hP).2.1 (by norm_num)
  apply Bose.VTag.mono (req := fun f => ∀ P ∈ D, ↑(gap P) < f.eval P)
  · refine tr ((T.map v.toWhole).bose V) (residue v.whole) residue_surjective
      (v.resPrime_dvd_whole hf.1) (v.toWhole ∘ (h • y j)) (le_refl s.m)
      D hc gap (cμ.mul continuousOn_const) hgap ?_
    intro P hP
    obtain ⟨he, hp, hd⟩ := hs P hP
    refine pass ha (fun i => (hr i).mono hT) j hf hv he hp hℓ ?_
    have hn : (v.resPrime.val : ℝ) ≠ 0 := by exact_mod_cast v.resPrime.property.ne_zero
    simpa only [mul_comm x, log_mul hn hp.ne', log_mul hn hx.ne', add_sub_add_left_eq_sub]
      using hd
  · intro f hf' Y hY hd
    have := hf' (of Y) ⟨_, mem_log_Icc.mpr ⟨hY, hd⟩, (of_s Y).symm⟩
    simpa only [PL.eval_of, gap, μ, of_s, EReal.toReal_coe, EReal.coe_le_coe_iff,
      mul_comm (Y 0)] using this.le

#print axioms tube
end OrbArithmetic.Points
