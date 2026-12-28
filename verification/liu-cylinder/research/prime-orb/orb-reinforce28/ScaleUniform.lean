import PulseChain
import ScaleRange

/-!
## Uniformity in the dilation parameter

For the price test one can replace the entire dilation band. Its low
conditions and height are unchanged, and its tags use the trimmed core.
For the excess predicate the band is part of the statement. Keep that
band and lower the scale parameter to any fixed positive lower bound.
-/
noncomputable section
namespace OrbArithmetic.Feasible
open Filter Real NumberField FieldTarget FieldTarget.PrimePairs
open OAI.NumberTheory.Transcendence.Tensor
open OAI.NumberTheory.ExtendedRiemannHypothesis
open Primes Activation Activation.High Activation.Extraction Activation.LowSensors
open scoped Topology Classical
set_option linter.concreteInstances false
set_option maxRecDepth 6000
set_option maxHeartbeats 1050000
open OrbArithmetic.Points
attribute [local instance] Mask.law LocalData.envelope Sensors.law Gain.law readKnowledge
open PrimeOrb.Charge (first)
open PrimeOrb.Pulse (copies)
open OrbArithmetic.Channel

variable {K : Type} [Field K] [NumberField K] {Q : DigitPrime K} {P U : ScaleParams}
  {q j : ℕ}

def reband (s : Scale q P) (e : P.J = U.J) (D : Band) (hD : RegularH s.b s.m U.c D) :
    Scale q U :=
  ⟨s.b,s.m,s.u,s.b_ge,s.m_eq.trans (by rw [e]),s.m_pow,s.L,s.core,D,s.regL,hD⟩

theorem adm {E ι : Type} [Fintype ι] {n C : ℕ}
    {V : View Plane E} {a : ι → Low Q E} {y : Fin n → E → 𝓞 K}
    {s : Scale Q.q P} (e : P.J = U.J) {D : Band} (hD : RegularH s.b s.m U.c D)
    (z : Admissible Q (reband s e D hD) C V a y) :
    Admissible Q s C V a y where
  low := z.low
  height := z.height
  tag t g j M hm :=
    z.tag ⟨t.toCoreTest,t.q_ne,t.l,t.mem⟩ ⟨g.available,g.low⟩ j M hm

theorem transfer {n C k l : ℕ} {L T : ℝ} {G : ColdPrice K} {J : ColdPrice (ZMod Q.q)}
    {s : Scale Q.q P} (e : P.J = U.J) {D : Band} (hD : RegularH s.b s.m U.c D)
    (z : Nested Q (reband s e D hD) G J C n k l L T) :
    Nested Q s G J C n k l L T := by
  obtain ⟨E,_,_,ι,_,V,a,y,u,h,g,d⟩ := z
  exact ⟨E,inferInstance,inferInstance,ι,inferInstance,V,a,y,
    ⟨adm e hD u.adm,u.small,u.onto,u.all⟩,h,g,d⟩

def standard (j : ℕ) (hj : 100000 ≤ j) : ScaleParams :=
  ⟨j,hj,1 / j,by
    have jp : 0 < j := by omega
    exact one_div_pos.mpr (by exact_mod_cast jp)⟩

theorem standard_band (s : Scale q P) (hj : 100000 ≤ j) (eq : P.J = j) :
    ∃ D, RegularH s.b s.m (standard j hj).c D := by
  let U := standard j hj
  have j2 : 2 ≤ (j:ℝ) := by exact_mod_cast (show 2 ≤ j by omega)
  have p : 0 < (j:ℝ) := by linarith
  have pos : 0 < U.c := U.c_pos
  have small : U.c ≤ 1/2 := one_div_le_one_div_of_le (by norm_num) j2
  have val : U.c^2 * U.J = U.c := by
    change (1/(j:ℝ))^2 * j = 1/j
    field_simp
  have b2 : 2 ≤ (s.b:ℝ) := by exact_mod_cast s.b_ge
  have large : 1/2 ≤ log s.b := by
    have t := log_le_log (by norm_num : (0:ℝ) < 2) b2
    linarith only [Real.log_two_gt_d9,t]
  have nn : 0 ≤ log s.b := by linarith
  have ok : U.c ≤ (2-U.c^2 * U.J) * log s.b := by
    rw [val]
    exact (small.trans large).trans (le_mul_of_one_le_left nn (by linarith only [small]))
  obtain ⟨D,h,_,_⟩ := partition (P:=U) s.b_ge
    (r:=⌈U.c * (U.J * log s.b)⌉₊) ⟨Nat.le_ceil _,PrimeOrb.Cutoff.rounding pos nn ok⟩
  refine ⟨D,?_⟩
  rw [s.m_eq,eq]
  exact h

theorem all_parameters {G : ColdPrice K} {J : ColdPrice (ZMod Q.q)}
    {C l m I I' : ℕ} {L T : ℝ} (hj : 100000 ≤ j)
    (z : PulseFamily Q (standard j hj) G J C l m
      (fun s => L + remainder Q I I' s) T) :
    ∃ b₀ : ℕ, ∀ P : ScaleParams, P.J = j → ∀ s : Scale Q.q P, b₀ ≤ s.b →
      Thin.overhead Q m ≤ (C:ℝ) * √(log s.m) ∧
      ∀ᶠ n : ℕ in atTop, 0 < n ∧ ∀ k : ℕ, l ≤ k →
        Thin.overhead Q k ≤ (C:ℝ) * √(log s.m) →
          Nested Q s G J C n k l (L + remainder Q I I' s) T := by
  rw [PulseFamily,Scale.large,eventually_comap,eventually_atTop] at z
  obtain ⟨b₀,late⟩ := z
  refine ⟨b₀,?_⟩
  intro P eq s big
  obtain ⟨D,hD⟩ := standard_band s hj eq
  have e : P.J = (standard j hj).J := eq
  have w := late s.b big (reband s e D hD) rfl
  refine ⟨w.1,?_⟩
  filter_upwards [w.2] with n h
  exact ⟨h.1,fun k le fit => transfer (s:=s) e hD (h.2 k le fit)⟩

theorem uniform (Q : DigitPrime K) (hq : 1000000 ≤ Q.q) (hj : 100000 ≤ j) :
    ∃ (H : ColdPrice (AlgebraicClosure ℚ)) (i : K →+* AlgebraicClosure ℚ)
      (J : ColdPrice (ZMod Q.q)), H.ProductFormulaAt i ∧ IsReduction (H.global i) Q.res J ∧
    ∃ (C I I' : ℕ) (M V L T : ℝ), 0 < T ∧
      first Q.q L + 200 * copies Q.q ≤ first Q.q V ∧
      first Q.q V + 700 + ⌊16000479999 / log Q.q⌋₊ ≤ first Q.q M ∧
    ∃ b₀ : ℕ, ∀ P : ScaleParams, P.J = j → ∀ s : Scale Q.q P, b₀ ≤ s.b →
      Thin.overhead Q (first Q.q M) ≤ (C:ℝ) * √(log s.m) ∧
      ∀ᶠ n : ℕ in atTop, 0 < n ∧ ∀ k : ℕ, first Q.q L ≤ k →
        Thin.overhead Q k ≤ (C:ℝ) * √(log s.m) →
          Nested Q s (H.restrict i) J C n k (first Q.q L) (L + remainder Q I I' s) T := by
  obtain ⟨H,i,J,pf,red,C,I,I',M,V,L,T,pos,a,b,z⟩ := ByChain.receiver Q hq (standard j hj)
  exact ⟨H,i,J,pf,red,C,I,I',M,V,L,T,pos,a,b,all_parameters hj z⟩

/-- Preserve the actual band when transporting excess. -/
lemma lower_parameter (s : Scale q P) (le : U.c ≤ P.c) :
    RegularH s.b s.m U.c s.H where
  subset := s.regH.subset
  le_card := (mul_le_mul_of_nonneg_right le (log_nonneg (by exact_mod_cast s.m_pos))).trans
    s.regH.le_card
  card_le := s.regH.card_le.trans (mul_le_mul_of_nonneg_right
    (by simpa only [one_div] using one_div_le_one_div_of_le U.c_pos le) (log_nonneg (by exact_mod_cast s.m_pos)))
  length i hi := le.trans (s.regH.length i hi)

theorem away [IsGalois ℚ K] (Q : DigitPrime K) (hq : 1000000 ≤ Q.q)
    (U : ScaleParams) :
    ∃ b₀ : ℕ, ∀ P : ScaleParams, P.J = U.J → U.c ≤ P.c →
      ∀ s : Scale Q.q P, b₀ ≤ s.b → ∀ g : Gal(K/ℚ), ¬ s.Excess g := by
  have z := ByChain.no_excess Q hq U
  rw [Scale.large,eventually_comap,eventually_atTop] at z
  obtain ⟨b₀,late⟩ := z
  exact ⟨b₀,fun _ e le s big => late s.b big (reband s e s.H (lower_parameter s le)) rfl⟩

#print axioms adm
#print axioms transfer
#print axioms standard_band
#print axioms all_parameters
#print axioms uniform
#print axioms away
end OrbArithmetic.Feasible
