import OrbTail
import OrbPrior

/-!
## Variable binary length and carry width

The word proof uses a plan for the current scale. The size of low digits
and the number of signals retain their original bounds. Reuse the local
OrbitFits increment and low estimate and the original summable credit.
-/
noncomputable section
namespace OrbArithmetic.Thin
open Filter Topology Real NumberField FieldTarget
open OAI.NumberTheory.ExtendedRiemannHypothesis
open Primes Activation DigitSum
open Windows (tail tail_nonneg high_tail tail_small tail_large)
open private low from OrbitFits
variable {K : Type} [Field K] [NumberField K] {sa : ScaleParams}

structure Plan where
  bits : ℕ
  slack : ℝ
  nonneg : 0 ≤ slack

def design (D : ℕ) (R : ℝ) (m : ℕ) : Plan :=
  ⟨⌈R * tail D m⌉₊,tail D m,tail_nonneg D m⟩

def outWidth (p : Plan) (Q : DigitPrime K) (m : ℕ) : ℝ :=
  ((m:ℝ) + p.bits) * Q.c + Q.C

def widthAt (p : Plan) (Q : DigitPrime K) (s : Scale Q.q sa) (j : ℕ) : ℝ :=
  s.N * Q.c + p.slack + credit s.N j

structure Ready (p : Plan) (Q : DigitPrime K) (D : ℕ) (s : Scale Q.q sa) : Prop where
  initial : outWidth p Q s.m ≤ widthAt p Q s s.m
  step (d : Digit s) :
    exp (widthAt p Q s d.j) +
      exp (d.j * Q.c + (if d.low then (s.m:ℝ) else 1) * (log d.R)^D) ≤
    exp (widthAt p Q s (d.j+1))

def extraHeight (Q : DigitPrime K) (R : ℝ) : ℝ := (R+1)*Q.c + Q.C

lemma extraHeight_pos (Q : DigitPrime K) {R : ℝ} (hR : 0 < R) : 0 < extraHeight Q R := by
  have := Q.C_pos
  have := Q.c_pos
  unfold extraHeight
  positivity

lemma designed_width (Q : DigitPrime K) (D : ℕ) {R : ℝ} (hR : 0 < R)
    {m : ℕ} (ht : 1 ≤ tail D m) :
    outWidth (design D R m) Q m ≤ m * Q.c + extraHeight Q R * tail D m := by
  have hi := (Nat.ceil_lt_add_one (mul_pos hR (zero_lt_one.trans_le ht)).le).le
  change ((m:ℝ) + (⌈R * tail D m⌉₊:ℝ)) * Q.c + Q.C ≤ _
  unfold extraHeight
  linarith only [mul_le_mul_of_nonneg_right hi Q.c_pos.le,
    mul_le_mul_of_nonneg_left ht (add_nonneg Q.c_pos.le Q.C_pos.le)]

lemma fits_old (Q : DigitPrime K) (D : ℕ) {R : ℝ} (hR : 0 < R) {C : ℝ} (hc : 0 < C) :
    ∀ᶠ m : ℕ in atTop, outWidth (design D R m) Q m ≤ m*Q.c + C*√(log m) := by
  have he := extraHeight_pos Q hR
  filter_upwards [(tail_large D).eventually (eventually_ge_atTop 1),
    tail_small D (div_pos hc he)] with m ht hs
  refine (designed_width Q D hR ht).trans (add_le_add_right ?_ _)
  calc
    _ ≤ extraHeight Q R * (C / extraHeight Q R * √(log m)) :=
      mul_le_mul_of_nonneg_left hs he.le
    _ = _ := by field_simp

theorem eventually_ready (Q : DigitPrime K) (D : ℕ) {R : ℝ} (hR : 0 < R) :
    ∀ᶠ s in Scale.large Q.q sa, Ready (design D R s.m) Q D s := by
  filter_upwards [Scale.tendsto_b.eventually (low Q D sa.c_pos),
    Scale.tendsto_m.eventually (high_tail D Q.c_pos),
    Scale.tendsto_m.eventually (fits_old Q D hR Q.c_pos)] with s hl hh hi
  have hsl := tail_nonneg D s.m
  constructor
  · have hN : 2 * (s.m:ℝ) ≤ s.N := by
      rw [Scale.N,Nat.cast_mul,Nat.cast_pow,mul_comm]
      exact mul_le_mul_of_nonneg_left
        (by nlinarith only [show 2 ≤ (s.b:ℝ) by exact_mod_cast s.b_ge]) (Nat.cast_nonneg _)
    have hm : 1 ≤ (s.m:ℝ) := by exact_mod_cast s.m_pos
    have hroot := (sqrt_le_sqrt (log_le_self (zero_le_one.trans hm))).trans
      (sqrt_le_self_iff.mpr (Or.inr hm))
    refine hi.trans ?_
    change _ ≤ (s.N:ℝ) * Q.c + tail D s.m + credit s.N s.m
    linarith only [mul_le_mul_of_nonneg_right hN Q.c_pos.le,hsl,
      mul_le_mul_of_nonneg_left hroot Q.c_pos.le,credit_nonneg s.m_le_N]
  intro d
  unfold widthAt
  apply OrbitFits.advance d.lt
  rw [add_assoc,← le_sub_iff_add_le',add_sub_right_comm,← sub_mul,mul_comm _ Q.c]
  by_cases hd : d.low
  · rw [ite_eq_left hd]
    exact (hl s le_rfl le_rfl d hd).trans (le_add_of_nonneg_right hsl)
  · rw [ite_eq_right hd,one_mul,Digit.R,d.r_high hd]
    exact hh _ (by rw [le_sub_iff_add_le,add_comm]; exact_mod_cast d.lt)

#print axioms designed_width
#print axioms eventually_ready
end OrbArithmetic.Thin
