import WingFrame
import WidthRadix

/-! ## Starting the word with a bounded angular loss

Uses the Prime Orb arithmetic library and OpenAI math revision
0a7d702ba75db81ba09de7600adeefcd637588c1, Apache-2.0.
-/
noncomputable section
namespace OrbArithmetic.Half
open FieldTarget Filter NumberField Real
open OAI.NumberTheory.ExtendedRiemannHypothesis
open Primes DigitSum Resonance Birth
open OAI.NumberTheory.Transcendence.Tensor (Plane)
set_option maxHeartbeats 900000
set_option maxRecDepth 5000
set_option linter.concreteInstances false
variable {K : Type} [Field K] [NumberField K] {sa : ScaleParams}
open OrbArithmetic.Thin
variable (p : Plan) (slots : ℕ)
variable {Q : DigitPrime K} {s : Scale Q.q sa} {H : ColdPrice K} {J : ColdPrice (ZMod Q.q)}
open OrbArithmetic.Thin

open FieldTarget.WordTrial (rate)
open OrbArithmetic.Radix (limit decode codes complete)
open private Thin.Label Thin.diag Thin.emptyLows
  Thin.rel_diag Thin.price_diag from OrbThinWord
open OrbArithmetic.Radix
open private Radix.output Radix.output_width
  Radix.embedWord Radix.embed_val
  Radix.decode_output Radix.final_diag Radix.price_read
  from WidthRadix


def wordQuota (r : ReadFrame) (Q : DigitPrime K) (s : Scale Q.q sa) (D j : ℕ) : ℝ :=
  (j : ℝ) * log Q.q * (1/2) + rate r * p.bits * log 2 -
    credit s.N j * penalty Q D - log Q.q

/-- Width and digit range are kept separately. Leading zeroes are allowed. -/
def Short (Q : DigitPrime K) (m : ℕ) {n : ℕ} {E : Type} (y : Fin n → E → 𝓞 K) : Prop :=
  ∀ i e, (Q.red (m+slots) (y i e)).val / Q.q^m < 2^p.bits

section
structure Progress (s : Scale Q.q sa) (H : ColdPrice K) (J : ColdPrice (ZMod Q.q))
    (D : ℕ) (r : ReadFrame) (j : ℕ)
    {E : Type} [Finite E] (V : View Plane E) {ι : Type} [Fintype ι] (lows : ι → Low Q E)
    {n : ℕ} (y w : Fin n → E → 𝓞 K) : Prop where
  rich : complete p slots Q s.m y
  short : Short p slots Q s.m y
  low : LowOK V n lows
    ((j : ℝ) * ((s.m : ℝ) * (s.b : ℝ) ^ 10))
    ((j : ℝ) * (s.m : ℝ) ^ D)
  has (i) (u) (hu : u ∈ r.anchors) : V.Has u (y i)
  output (i e) : WidthLE (y i e) (limit slots Q s.m)
  width (i e) : WidthLE (w i e) (widthAt p Q s j)
  tag {k : Type} [Field k] {A : SpectralAlgebra k s.m}
      (t : TagTest Q s A E) (good : t.Good V lows)
      (i : Fin n) (P : Plane) (hs : P 0 = 1) :
    A.Pass s.m (t.eval (w i - y i)) (Momentum.of P)
  price :
    n * wordQuota p r Q s D j ≤
      J.center (V.withFinal lows (codes p slots Q s.m y)) - H.center V - charge lows +
      J.readCost (V.withFinal lows (codes p slots Q s.m y)) (residue Q j w) r.F

variable (Q)

/-- Progress to depth `j`, at fixed lane count. -/
def Reach (s : Scale Q.q sa) (H : ColdPrice K) (J : ColdPrice (ZMod Q.q))
    (D : ℕ) (r : ReadFrame) (n j : ℕ) : Prop :=
  ∃ (E : Type) (_ : Finite E) (_ : Nonempty E) (ι : Type) (_ : Fintype ι)
    (V : View Plane E) (lows : ι → Low Q E)
    (y w : Fin n → E → 𝓞 K), Progress p slots s H J D r j V lows y w
end

variable {D : ℕ} {r : ReadFrame}
theorem start {n : ℕ} [FiniteRead] (cap : 2^p.bits ≤ Q.q^slots)
    (fit : limit slots Q s.m ≤ widthAt p Q s s.m) (hr : Frame s r) :
    Reach p slots Q s H J D r n s.m := by
  refine ⟨Thin.Label p Q s.m n, inferInstance, inferInstance, Empty, inferInstance,
    Thin.diag p Q s.m n r.anchors r.anchors, Thin.emptyLows p Q s.m n, Radix.output p slots Q s.m, Radix.output p slots Q s.m, {
      rich := fun v => ⟨(0,v), fun i => Radix.decode_output p slots Q _ cap _ _⟩
      short := by
        intro i t
        unfold Radix.output
        rw [AxisRadix.packed_read, Radix.embed_val _ _ _ cap,
          Nat.add_mul_div_left _ _ (pow_pos Q.q_pos _), Nat.div_eq_of_lt (t.1 i).val_lt,zero_add]
        exact (t.2 i).val_lt
      low := ?_
      has i u hu := fun x y h => congrArg _ (Prod.ext (((Thin.rel_diag ..).mp h).1 hu)
                                                   (((Thin.rel_diag ..).mp h).2 hu))
      output := Radix.output_width p slots Q s.m
      width i e := (Radix.output_width p slots Q s.m i e).mono fit
      tag _ _ _ _ _ := by simp
      price := ?_
    }⟩
  · constructor
    · exact fun i => i.elim
    · rw [Fintype.sum_empty]; positivity
    · rw [Fintype.card_empty, Nat.cast_zero]; positivity
    all_goals exact fun i => i.elim
  rw [Radix.final_diag _ _ _ _ _ _ cap, Thin.price_diag, Thin.price_diag, Radix.price_read, charge, Fintype.sum_empty, sub_zero]
  have block := hr.integral
  have hull : Cell.hull (insert finalSite r.anchors) =
      Cell.hull r.anchors ⊔ Cell.seg finalSite := by
    exact eq_of_forall_ge_iff fun _ => by simp only [Cell.hull_le, sup_le_iff,
      Cell.seg_le, Finset.forall_mem_insert, and_comm]
  rw [hull]
  unfold wordQuota rate ReadFrame.cell
  have := log_q_pos Q
  have lt : 0 < log 2 := log_pos (by norm_num)
  have loss := mul_nonneg (credit_nonneg s.m_le_N) (penalty_nonneg Q D)
  have hn : 0 < (s.N:ℝ) := by exact_mod_cast s.m_pos.trans_le s.m_le_N
  have hcost : (s.m : ℝ) * (s.N:ℝ)⁻¹ ≤ 1 := by
    rw [← div_eq_mul_inv, div_le_one hn]
    exact_mod_cast s.m_le_N
  linear_combination (n : ℝ) * s.m * log Q.q * block +
    (n : ℝ) * loss + (n : ℝ) * log Q.q * hcost

#print axioms start
end OrbArithmetic.Half
