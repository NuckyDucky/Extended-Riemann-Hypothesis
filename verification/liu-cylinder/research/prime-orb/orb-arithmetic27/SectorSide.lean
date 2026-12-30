import SectorUniform
import SectorPair
import WidthPrice

/-! ## Retain half the low budget through realization

Uses the OpenAI math plane and price API, revision
0a7d702ba75db81ba09de7600adeefcd637588c1, Apache-2.0.
-/
noncomputable section
namespace OrbArithmetic.Sectors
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

open OrbArithmetic.Thin
variable {m slots : ℕ} {p : Plan} {D D' : Cell} {r t : ReadFrame}

open OrbArithmetic.Radix
open FieldTarget.WordTrial (rate rate_lower)
attribute [local instance] readKnowledge
variable {G : ColdPrice K} {J : ColdPrice (ZMod Q.q)}
  {I bits : ℕ} {M loss : ℝ} {hm : 0 ≤ M}

lemma half_budget (s : Scale Q.q sa) (hC : I+4 ≤ C) :
    (s.N : ℝ) * ((s.m : ℝ) * (s.b : ℝ)^10) ≤ (s.m:ℝ)^2 * (s.b:ℝ)^50 / 2 ∧
    (s.N : ℝ) * (s.m:ℝ)^I ≤ (s.m:ℝ)^C / 2 := by
  have hb : 2 ≤ (s.b:ℝ) := by exact_mod_cast s.b_ge
  have hm : 2 ≤ (s.m:ℝ) := by exact_mod_cast s.m_ge
  have hb' : 1 ≤ (s.b:ℝ) := by linarith
  have hm' : 1 ≤ (s.m:ℝ) := by linarith
  constructor
  · rw [Scale.N,Nat.cast_mul,Nat.cast_pow,mul_mul_mul_comm,← pow_two,← pow_add,
      le_div_iff₀ (by norm_num : (0:ℝ)<2)]
    calc
      _ ≤ (s.m:ℝ)^2 * (s.b:ℝ)^(2+10) * s.b := by gcongr
      _ = (s.m:ℝ)^2 * (s.b:ℝ)^13 := by ring
      _ ≤ _ := by gcongr; norm_num
  · rw [le_div_iff₀ (by norm_num : (0:ℝ)<2)]
    calc
      _ ≤ (s.m:ℝ)^3 * (s.m:ℝ)^I * s.m := by gcongr; exact s.N_le
      _ = (s.m:ℝ)^(I+4) := by rw [pow_add]; ring
      _ ≤ _ := pow_le_pow_right₀ hm' hC

structure Side (Q : DigitPrime K) (s : Scale Q.q sa) (G : ColdPrice K)
    (J : ColdPrice (ZMod Q.q)) (C slots bits : ℕ) (loss : ℝ) (r : ReadFrame) (n : ℕ)
    {E ι : Type} [Finite E] [Fintype ι] (V : View Plane E)
    (a : ι → Low Q E) (y : Fin n → E → 𝓞 K) : Prop where
  adm : Admissible Q s C V a y
  half : Half (Q:=Q) s C n V a
  bound : ∀ j e, WidthLE (y j e) (limit slots Q s.m)
  has : ∀ j u, u ∈ r.anchors → V.center.Has u (y j)
  low : rate r * bits * log 2 - loss ≤ gain G J V a (Radix.codes (fixed bits 0 le_rfl) slots Q s.m y)

lemma side [NeZero n] (hC : I+4 ≤ C) (hr : r.Good)
    (bound : ∀ U : Plan, floorPrice U Q I r + fee U Q + s.N * log Q.q * r.F.mass ≤
      wordQuota U r Q s I s.N)
    (fit : Thin.overhead Q slots ≤ C * √(log s.m))
    (reach : Reach (fixed bits M hm) slots Q s G J I r n s.N) :
    ∃ (E : Type) (_ : Finite E) (_ : Nonempty E) (ι : Type) (_ : Fintype ι)
        (V : View Plane E) (a : ι → Low Q E) (y : Fin n → E → 𝓞 K),
      Side Q s G J C slots bits (err (fixed 0 M hm) Q I) r n V a y := by
  let p := fixed bits M hm
  obtain ⟨E,_,_,ι,_,V,a,y,w,prog⟩ := reach
  have hy : limit slots Q s.m ≤ s.m * Q.c + C * √(log s.m) := by
    rw [limit_eq]; exact add_le_add le_rfl fit
  have block := of_progress p slots prog hr (by omega : I+3 ≤ C) hy (bound p)
  obtain ⟨W,adm,narrow,_,hx,hg⟩ := Last.realize p slots block (r := r) prog.has
  refine ⟨_,inferInstance,inferInstance,ι,inferInstance,W,_,_,adm,?_,narrow,hx,hg⟩
  obtain ⟨h₁,h₂⟩ := half_budget (Q:=Q) s hC
  have u := prog.low.mono h₁ h₂
  exact ⟨adm.low.holds,u.budget,u.card,u.v_le,u.inv_s_le,u.card_S_le⟩

#print axioms half_budget
#print axioms side
end OrbArithmetic.Sectors
