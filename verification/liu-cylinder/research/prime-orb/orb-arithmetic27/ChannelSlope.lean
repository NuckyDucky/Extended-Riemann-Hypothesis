import ChannelFraction
import ChannelOrder

/-! ## Sharp prices as a function of the extra width

Uses the OpenAI math plane and price API, revision
0a7d702ba75db81ba09de7600adeefcd637588c1, Apache-2.0.
-/
noncomputable section
namespace OrbArithmetic.Channel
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
open OrbArithmetic.Radix (limit limit_eq)
open OrbArithmetic.Sectors (high mirror flipLow)
variable {G : ColdPrice K} {J : ColdPrice (ZMod Q.q)} {slots m : ℕ}
  {l l' : ℝ} {proj : E → X} {next : F → E}
  {B U : View Plane X} {u v : X → Fin n → ZMod (Q.q^slots)}
open OrbArithmetic.Cylinders OrbArithmetic.Signed
open OrbArithmetic.Spectrum
open OrbArithmetic.Radix (seen tuple)
variable {bits d k : ℕ}
variable {A : Type} [Field A] {H : ColdPrice A} {i : K →+* A}

open OrbArithmetic.Half (tilt)
variable {x : ℝ}

def rounding (Q : DigitPrime K) :=
  ((Module.finrank ℚ K:ℝ) * Q.C + log Q.q + log 2)/100

lemma rounding_pos (Q : DigitPrime K) : 0 < rounding Q := by
  have ht := Q.C_pos
  have h₂ : 0 < log 2 := log_pos (by norm_num)
  have hq : 0 < log Q.q := log_pos (by exact_mod_cast Q.q_one_lt)
  unfold rounding
  positivity

theorem both_slope (hx : Q.C ≤ x) :
    tilt K x - rounding Q < bothCost (capacityBits Q x) ∧
    bothCost (capacityBits Q x) ≤ tilt K x := by
  have h₂ : 0 < log 2 := log_pos (by norm_num)
  have hq : 0 < log Q.q := log_pos (by exact_mod_cast Q.q_one_lt)
  have hd : 0 < (Module.finrank ℚ K:ℝ) := by exact_mod_cast Module.finrank_pos
  have eq : Q.c*(Module.finrank ℚ K:ℝ) = log Q.q := div_mul_cancel₀ _ hd.ne'
  have le := (le_div_iff₀ h₂).mp (Nat.floor_le
    (div_nonneg (mul_nonneg (Nat.cast_nonneg (places Q x)) hq.le) h₂.le))
  have hp := places_fit (Q:=Q) hx
  unfold overhead at hp
  rw [← show capacityBits Q x = ⌊(places Q x:ℝ) * log Q.q / log 2⌋₊ from rfl] at le
  have hi := mul_le_mul_of_nonneg_right hp hd.le
  rw [add_mul,mul_assoc,eq] at hi
  unfold tilt bothCost rounding
  exact ⟨by linarith only [lower_bits Q x], by linarith only [hi,le,mul_nonneg Q.C_pos.le hd.le]⟩

/-- The correction for the incomplete final block is kept exactly.
The error bound is independent of the chosen block depth. -/
def line (Q : DigitPrime K) (d : ℕ) (x : ℝ) :=
  fraction d * tilt K x + rest d (capacityBits Q x)

theorem first_slope (d : ℕ) (hx : Q.C ≤ x) :
    line Q d x - rounding Q < firstCost d (capacityBits Q x) ∧
    firstCost d (capacityBits Q x) ≤ line Q d x := by
  obtain ⟨lo,hi⟩ := both_slope hx
  rw [split,line]
  have fp := fraction_pos d
  have fu := (fraction_lt d).trans ceilingFraction_lt
  constructor
  · linarith only [mul_lt_mul_of_pos_left lo fp,mul_lt_mul_of_pos_right fu (rounding_pos Q)]
  exact add_le_add (mul_le_mul_of_nonneg_left hi fp.le) le_rfl


variable (P R : Type) [Field P] [Field R] [IsAlgClosed P] [IsAlgClosed R]
  [CharP P 277] [CharP R 139]

variable [Finite E] [Nonempty E] [Fintype ι] [NeZero n]

theorem slope_cap (ord : CenterLE G J) (adm : Admissible Q s C V a y)
    (hx : Q.C ≤ x) (e : Packing d (capacityBits Q x)) (t : Choices d (capacityBits Q x) n) :
    seen Q s.m (places Q x) (capacityBits Q x) G J V a y (first P R e t) ≤ line Q d x ∧
    seen Q s.m (places Q x) (capacityBits Q x) G J V a y (totals P R e t) ≤ tilt K x := by
  have hp := ord.bound adm (places Q x) (first P R e t)
  have hq := ord.bound adm (places Q x) (totals P R e t)
  rw [first_price] at hp
  rw [both_price] at hq
  exact ⟨hp.trans (first_slope d hx).2,hq.trans (both_slope (Q:=Q) hx).2⟩

omit [Nonempty E] in
theorem slope_floor (h : Universal Q s G J C (places Q x) l V a y)
    (hx : Q.C ≤ x) (e : Packing d (capacityBits Q x)) (t : Choices d (capacityBits Q x) n) :
    line Q d x - (rounding Q + l) <
      seen Q s.m (places Q x) (capacityBits Q x) G J V a y (first P R e t) ∧
    tilt K x - (rounding Q + l) <
      seen Q s.m (places Q x) (capacityBits Q x) G J V a y (totals P R e t) := by
  have hp := (h.read le_rfl (bits_fit Q x)).2 _ (first P R e t)
  have hq := (h.read le_rfl (bits_fit Q x)).2 _ (totals P R e t)
  rw [first_price] at hp
  rw [both_price] at hq
  rw [← sub_sub,← sub_sub]
  exact ⟨(sub_lt_sub_right (first_slope d hx).1 l).trans_le hp,
    (sub_lt_sub_right (both_slope (Q:=Q) hx).1 l).trans_le hq⟩

#print axioms rounding_pos
#print axioms both_slope
#print axioms first_slope
#print axioms slope_cap
#print axioms slope_floor
end OrbArithmetic.Channel
