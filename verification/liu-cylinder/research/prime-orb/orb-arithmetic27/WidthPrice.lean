import WidthOffer
import WidthRow

/-! ## Joint prices at the arithmetic cylinders

Adapts the Prime Orb word and carry proofs and OpenAI math DigitSum
(revision 0a7d702ba75db81ba09de7600adeefcd637588c1, Apache-2.0).
-/
noncomputable section
namespace OrbArithmetic.Radix
open OrbArithmetic.Thin
open FieldTarget Filter NumberField Real
open OAI.NumberTheory.ExtendedRiemannHypothesis
open Primes DigitSum Resonance Birth
open OAI.NumberTheory.Transcendence.Tensor (Plane)
set_option maxHeartbeats 900000
set_option maxRecDepth 5000
set_option linter.concreteInstances false
open FieldTarget.WordTrial (rate rate_lower)
open FieldTarget.AxisLedger (carryOverhead Extended liftPart)

open OrbArithmetic.Cylinders
open OrbArithmetic.Points
open Signed Activation Activation.Extraction
attribute [local instance] readKnowledge

variable {K : Type} [Field K] [NumberField K] {sa : ScaleParams}
  {Q : DigitPrime K} {s : Scale Q.q sa} {G : ColdPrice K} {J : ColdPrice (ZMod Q.q)}
  {E ι X : Type} [Finite E] [Nonempty E] [Fintype ι]
  {n slots bits C : ℕ} [NeZero n] {loss : ℝ}
  {V : View Plane E} {a : ι → Low Q E} {y : Fin n → E → 𝓞 K}

def seen (Q : DigitPrime K) (m slots bits : ℕ) (G : ColdPrice K) (J : ColdPrice (ZMod Q.q))
    (V : View Plane E) (a : ι → Low Q E) (y : Fin n → E → 𝓞 K) (f : Words bits n → X) :=
  jointGain G J V a n (f ∘ tuple (fixed bits 0 le_rfl) slots Q m y)

def slope : ℝ := apertureMass/100

lemma slope_pos : 0 < slope := by unfold slope; exact div_pos apertureMass_pos (by norm_num)

theorem Sample.floor (h : Sample Q s G J C slots bits loss n V a y)
    (f : Words bits n → X) (j : ℕ) (hj : j ≤ bits)
    (fib : ∀ x, Nat.card {w // f w = x} ≤ 2^(j*n)) :
    slope * ((bits:ℝ)-j) * log 2 - loss ≤ seen Q s.m slots bits G J V a y f := by
  obtain ⟨r,hr,hx,hg⟩ := h.price
  have hn : 0 < (n:ℝ) := by exact_mod_cast NeZero.pos n
  have h' := observed (fixed bits 0 le_rfl) slots (H := G) (J := J) (a := a) (m := s.m) hx f fib
  rw [Nat.cast_pow,Nat.cast_ofNat,log_pow,Nat.cast_mul] at h'
  have inner : rate r * ((bits:ℝ)-j) * log 2 - loss ≤ seen Q s.m slots bits G J V a y f := by
    refine le_trans ?_ h'
    rw [le_sub_comm,div_le_iff₀ hn]
    linear_combination (n : ℝ) * hg
  exact le_trans (sub_le_sub (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (rate_lower hr) (sub_nonneg.mpr (by exact_mod_cast hj)))
    (log_nonneg (by norm_num))) le_rfl) inner

omit [Nonempty E] [NeZero n] in
theorem seen_eq {m : ℕ} (f : Words bits n → X) (hf : Function.Injective f) :
    seen Q m slots bits G J V a y f = gain G J V a (codes (fixed bits 0 le_rfl) slots Q m y) :=
  exact_gain (fixed bits 0 le_rfl) slots (Q := Q) (m := m)
    (H := G) (J := J) (V := V) (a := a) (y := y) f hf

theorem Sample.full (h : Sample Q s G J C slots bits loss n V a y)
    (f : Words bits n → X) (hf : Function.Injective f) :
    slope * bits * log 2 - loss ≤ seen Q s.m slots bits G J V a y f := by
  simpa only [Nat.cast_zero,sub_zero] using h.floor f 0 (Nat.zero_le _)
    (fun x => by simpa using singleton hf x)

variable {A : Type} [Field A] [IsAlgClosed A] [IsGalois ℚ K] {H : ColdPrice A} {i : K →+* A}

theorem Sample.upper (h : Sample Q s (H.restrict i) J C slots bits loss n V a y)
    {j : ℕ} (ok : Points.Ready Q (C+j) s) (hPF : H.ProductFormulaAt i)
    (hred : IsReduction (H.global i) Q.res J) (f : Words bits n → X) :
    seen Q s.m slots bits (H.restrict i) J V a y f ≤
      1/(s.m:ℝ)^j + Width.cost (Module.finrank ℚ K) (overhead Q slots) + 1/2 :=
  Width.universal ok (overhead_pos Q slots).le hPF h.adm h.narrow hred
    (f ∘ tuple (fixed bits 0 le_rfl) slots Q s.m y)
    (fun _ _ e => congrArg f (funext fun j => congrArg (decode (fixed bits 0 le_rfl) slots Q s.m) (e j)))

#print axioms Sample.floor
#print axioms seen_eq
#print axioms Sample.full
#print axioms Sample.upper
end OrbArithmetic.Radix
