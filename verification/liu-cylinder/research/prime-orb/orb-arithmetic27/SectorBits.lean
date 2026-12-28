import SectorDouble
import WidthRange

/-! ## Passing to the binary block with a single overflow bit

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

open OrbArithmetic.Spectrum OrbArithmetic.Cylinders Signed
variable {x : ℝ}

lemma upper_bits (Q : DigitPrime K) (x : ℝ) :
    Q.q ^ places Q x < 2 ^ capacityBits Q x * 2 := by
  have h := (div_lt_iff₀ (log_pos (by norm_num : (1:ℝ)<2))).mp
    (show places Q x * log Q.q / log 2 < (capacityBits Q x:ℝ) + 1 from Nat.lt_floor_add_one _)
  have hq : 0 < (Q.q:ℝ) := by exact_mod_cast Q.prime_q.pos
  have e : (Q.q:ℝ) ^ places Q x < 2 ^ capacityBits Q x * 2 := by
    rw [← log_lt_log_iff (by positivity) (by positivity),log_mul (by positivity) (by norm_num),
      log_pow,log_pow]
    linarith only [h]
  exact_mod_cast e

lemma top_inj (w : Q.q ^ slots < 2 ^ bits * 2) {u v : 𝓞 K}
    (h : decode (fixed bits 0 le_rfl) slots Q m u = decode (fixed bits 0 le_rfl) slots Q m v)
    (e : decide (2^bits ≤ (high Q m slots u).val) = decide (2^bits ≤ (high Q m slots v).val)) :
    high Q m slots u = high Q m slots v := by
  have eu := (high Q m slots u).val_lt.trans w
  have ev := (high Q m slots v).val_lt.trans w
  have he := congrArg ZMod.val h
  change ((↑((Q.red (m+slots) u).val / Q.q^m : ℕ) : ZMod (2^bits))).val =
    ((↑((Q.red (m+slots) v).val / Q.q^m : ℕ) : ZMod (2^bits))).val at he
  rw [ZMod.val_natCast,ZMod.val_natCast,← high_val,← high_val] at he
  apply ZMod.val_injective
  by_cases h' : 2^bits ≤ (high Q m slots u).val
  · have v' : 2^bits ≤ (high Q m slots v).val := of_decide_eq_true (by rw [← e]; exact decide_eq_true h')
    rw [Nat.mod_eq_sub_mod h', Nat.mod_eq_sub_mod v',
      Nat.mod_eq_of_lt (by omega : (high Q m slots u).val-2^bits < 2^bits),
      Nat.mod_eq_of_lt (by omega : (high Q m slots v).val-2^bits < 2^bits)] at he
    omega
  · have v' : ¬ 2^bits ≤ (high Q m slots v).val := by
      intro hv; simp [h',hv] at e
    rwa [Nat.mod_eq_of_lt (lt_of_not_ge h'),Nat.mod_eq_of_lt (lt_of_not_ge v')] at he

lemma compression [Finite E] [Nonempty E] [Fintype ι] [NeZero n]
    (w : Q.q ^ slots < 2 ^ bits * 2) (f : Words bits n → X) (hf : Function.Injective f) :
    jointGain G J V a n (tops Q m slots y) - log 2 / 100 ≤
      seen Q m slots bits G J V a y f := by
  let overflow : E → Fin n → Bool := fun e j => decide (2^bits ≤ (tops Q m slots y e j).val)
  let U := V.withLows a ⊔ View.copy finalSite (f ∘ tuple (fixed bits 0 le_rfl) slots Q m y)
  have le : V.withLows a ⊔ View.copy finalSite (tops Q m slots y) ≤ U ⊔ View.copy finalSite overflow := by
    intro u e e' rel
    refine ⟨rel.1.1,fun hu => funext fun j => ?_⟩
    exact top_inj (m:=m) (u:=y j e) (v:=y j e') w (congrFun (hf (rel.1.2 hu)) j)
      (congrFun (rel.2 hu) j)
  have h := (J.center_mono le).trans (copy_bits J overflow)
  have hn : 0 < (n:ℝ) := by exact_mod_cast NeZero.pos n
  unfold seen jointGain
  rw [sub_le_iff_le_add, div_le_iff₀ hn,add_mul,div_mul_cancel₀ _ hn.ne']
  unfold U at h
  linarith only [h]

#print axioms upper_bits
#print axioms top_inj
#print axioms compression
end OrbArithmetic.Sectors
