import WidthPhases
import ArcRegular

/-! ## An auxiliary scale for each digit prime

Uses the OpenAI math plane and price API, revision
0a7d702ba75db81ba09de7600adeefcd637588c1, Apache-2.0.
-/
noncomputable section
namespace OrbArithmetic.Envelope
open Filter Real NumberField FieldTarget MeasureTheory
open OAI.NumberTheory.Transcendence.Tensor OAI.NumberTheory.Transcendence.Arith
open OAI.NumberTheory.ExtendedRiemannHypothesis
open Primes Activation Activation.Extraction
open OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror (reflY reflY_zero reflY_one reflY_symm reflY_reflY reflY_eq)
open scoped Classical RealInnerProductSpace Topology
set_option linter.concreteInstances false
set_option maxRecDepth 5000
set_option maxHeartbeats 950000

variable {K : Type} [Field K] [NumberField K] {Q : DigitPrime K} {sa : ScaleParams}
  {s : Scale Q.q sa} {E ι X : Type} {n C : ℕ} {V : View Plane E}
  {a : ι → Low Q E} {y : Fin n → E → 𝓞 K}

variable {F κ : Type} {W : View Plane F} {b : κ → Low Q F} {z : Fin n → F → 𝓞 K}

open OrbArithmetic.Sampling
variable {q J : ℕ}

/-- Squaring the base used for the dilation band includes q=2. The
fundamental band and residue map still use q. -/
theorem auxiliary (hp : q.Prime) (hq : 1 ≤ log ((q^2 : ℕ):ℝ)) (hj : 100000 ≤ J)
    (n : ℕ) (hn : 0 < n) :
    ∃ t : Scale q (params (q^2) J hq hj), t.b = (q^2)^n := by
  let b := (q^2)^n
  have qb : q ≤ b := by
    unfold b
    rw [← pow_mul]
    simpa using Nat.pow_le_pow_right hp.pos (show 1 ≤ 2*n by omega)
  have two : 2 ≤ b := hp.two_le.trans qb
  have bp := hp.pos.trans_le qb
  have m8 : 8 ≤ b^J := by
    have e := (Nat.pow_le_pow_left two 3).trans (Nat.pow_le_pow_right bp
      (by omega : 3 ≤ J))
    exact e
  have bm : b ≤ b^J := by
    simpa using Nat.pow_le_pow_right bp (by omega : 1 ≤ J)
  have q1 : 1 < (q:ℝ) := by exact_mod_cast hp.one_lt
  let L := Band.single zero_lt_one q1
  have fund : L.Fundamental q := Band.fundamental_single _ _ q1 (by simp)
  have dom : L.carrier ⊆ Set.Icc (1/(b:ℝ)) b := by
    rw [show L = Band.single zero_lt_one q1 from rfl,Band.carrier_single]
    exact Set.Icc_subset_Icc (by
      have t : (1:ℝ) ≤ b := by exact_mod_cast bp
      simpa using one_div_le_one_div_of_le zero_lt_one t) (by exact_mod_cast qb)
  obtain ⟨C,reg⟩ := Varying.regular two m8 bm L fund dom
    (by rw [show L = Band.single zero_lt_one q1 from rfl,Band.card_single]
        exact pow_pos (pow_pos bp _) _)
  obtain ⟨H,hr,_⟩ := all_phases hq hj hn
  refine ⟨⟨b,b^J,2*n*J,two,rfl,?_,L,C,H,reg,hr⟩,rfl⟩
  unfold b
  rw [pow_mul q (2*n) J,pow_mul q 2 n]

theorem cofinal (hp : q.Prime) :
    ∃ sa : ScaleParams, (Scale.large q sa).NeBot := by
  have hq : 1 ≤ log ((q^2:ℕ):ℝ) := by
    rw [Nat.cast_pow,log_pow]
    have h := log_le_log (by norm_num : (0:ℝ) < 2) (show (2:ℝ) ≤ q by exact_mod_cast hp.two_le)
    push_cast
    linarith only [Real.log_two_gt_d9,h]
  refine ⟨params (q^2) 100000 hq le_rfl,?_⟩
  rw [Filter.neBot_iff]
  intro h
  have empty : ∀ᶠ _s in Scale.large q (params (q^2) 100000 hq le_rfl), False := by
    rw [h];simp
  rw [Scale.large,eventually_comap] at empty
  have ht : 1 < q^2 := one_lt_pow₀ hp.one_lt (by decide)
  obtain ⟨n,hn,t⟩ := ((eventually_gt_atTop 0).and
    ((tendsto_pow_atTop_atTop_of_one_lt ht).eventually empty)).exists
  obtain ⟨s,hb⟩ := auxiliary hp hq (le_refl 100000) n hn
  exact t s hb

#print axioms auxiliary
#print axioms cofinal
end OrbArithmetic.Envelope
