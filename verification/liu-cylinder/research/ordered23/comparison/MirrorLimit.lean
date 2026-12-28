import MirrorCode
import HiddenRange
/- Consequences for the actual OpenAI math Resonance.Setup.MirrorBudget.
The input Y is held at the mirror, so it can be used in decoding. -/
noncomputable section
namespace Mirror23
open OAI.NumberTheory.ExtendedRiemannHypothesis
open OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance
open OAI.NumberTheory.Transcendence.Tensor
open Real MeasureTheory
open scoped Classical RealInnerProductSpace

variable {q n : ℕ} [Fact q.Prime] {p : Params q} {E : Type} [Finite E] [Nonempty E]
    {V : View Plane E} (s : Setup p V n (ZMod q)) (J : ColdPrice (ZMod q))

lemma fifth : 1/5 ≤ c := by
  unfold c
  nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2), Real.sqrt_nonneg 2]

set_option maxRecDepth 8192 in
lemma estimate {B W l z : ℝ} (hB : 10000 ≤ B) (hw : B^111 + 1 ≤ W)
    (l0 : 0 ≤ l) (lb : l ≤ B)
    (m : n * (l * c - (B^110)⁻¹) ≤ bill (-W) * z) :
    n*l - z ≤ n * (10 / B^110) := by
  have b : 0 < B := by linarith
  have nw : 1 < W := (lt_add_of_pos_left 1 (pow_pos b 111)).trans_le hw
  obtain ⟨lo,hi⟩ := small_loss nw
  have err : bill (-W)*l ≤ c*l + (B^110)⁻¹ := by
    have g : l / (W-1) ≤ (B^110)⁻¹ := by
      rw [← one_div, div_le_div_iff₀ (sub_pos.mpr nw) (pow_pos b 110)]
      have a := mul_le_mul_of_nonneg_right lb (pow_pos b 110).le
      rw [← pow_succ'] at a
      change l * B^110 ≤ B^111 at a
      rw [one_mul]
      exact a.trans (le_sub_iff_add_le.mpr hw)
    rw [div_eq_inv_mul] at g
    linarith only [g,mul_le_mul_of_nonneg_right hi l0,inv_pos.mpr (pow_pos b 110)]
  rcases le_total z (n*l) with small|big
  · have u := mul_le_mul_of_nonneg_right (fifth.trans lo) (sub_nonneg.mpr small)
    rw [div_eq_mul_inv]
    linarith only [u,m,mul_le_mul_of_nonneg_left err (Nat.cast_nonneg n)]
  · exact (sub_nonpos.mpr big).trans (mul_nonneg (Nat.cast_nonneg _) (div_nonneg (by norm_num) (pow_pos b _).le))

omit [Fact q.Prime] in
theorem capacity {z : ℝ} (h : n * (log q*c - (p.B^110)⁻¹) ≤ bill (-p.W)*z) :
    n*log q - z ≤ n*(10 / p.B^110) := by
  have a : 10000 ≤ p.B := by linarith [p.B_ge]
  have b : 1 ≤ p.B := by linarith
  have w : p.B^111 + 1 ≤ p.W := by
    have d := pow_le_pow_right₀ b (by decide : 112 ≤ 5000)
    rw [Params.W]
    rw [show 112 = 111+1 from rfl,pow_succ] at d
    nlinarith [one_le_pow₀ b (n := 111)]
  have qq : (1:ℝ) ≤ q := by exact_mod_cast (show 1 ≤ q from le_trans (by decide) p.q_ge)
  exact estimate a w (log_nonneg qq)
    (by linarith [log_le_sub_one_of_pos (by linarith : (0:ℝ) < q),p.q_le]) h

theorem rich_fiber (h : s.MirrorBudget J) :
    ∃ a, n * log q - log (Nat.card (HiddenRange.fiber (input s) (output s) a)) ≤
      n * (10 / p.B^110) := by
  obtain ⟨a,z,hz⟩ := HiddenRange.ranked (input s) (output s)
  exact ⟨a,capacity (pair_code s J z (fun e f he => (hz e f he).mpr)
    (fun e f he => (hz e f he).mp) h)⟩

theorem lanes (hn : 0 < n) (h : s.MirrorBudget J) :
    p.B^110 * log q ≤ 10 * n := by
  let j : Fin n := ⟨0,hn⟩
  let T := Finset.univ.erase j
  let z := fun e (l : T) => output s e l
  have enc : ∀ e f, input s e = input s f → output s e = output s f → z e = z f :=
    fun e f _ he => funext fun l => congrFun he l
  have dec : ∀ e f, input s e = input s f → z e = z f → output s e = output s f := by
    intro e f he hz
    exact HiddenRange.drop_one (input s e) (input s f) (s.ctrl e).symm (s.ctrl f).symm j he
      (fun l hl => congrFun hz ⟨l,Finset.mem_erase.mpr ⟨hl,Finset.mem_univ _⟩⟩)
  have b := capacity (pair_code s J z enc dec h)
  have ct : Fintype.card T = n-1 := by simp [T]
  rw [Nat.card_eq_fintype_card,Fintype.card_fun,ct,ZMod.card,Nat.cast_pow,log_pow,
    Nat.cast_sub hn,Nat.cast_one,← mul_div_assoc,le_div_iff₀ (pow_pos p.B_pos _)] at b
  linarith only [b]

#print axioms capacity
#print axioms rich_fiber
#print axioms lanes
end Mirror23
