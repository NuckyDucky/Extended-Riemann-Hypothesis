import RayTests
import RayHalf

/-! ## The signed readings are exact differences of sharp prime windows -/
noncomputable section
namespace OrbArithmetic.Sharp
open Filter Real Finset MeasureTheory
open OAI.NumberTheory.ExtendedRiemannHypothesis Primes
open scoped Classical Topology
set_option maxHeartbeats 900000
set_option maxRecDepth 6000
set_option linter.concreteInstances false

variable {n : ℕ} {C : Finset Cell} {T h R : ℝ}

def vector (C : Finset Cell) (n : ℕ) (w : Weight) (h b z : ℝ) : Option (↥C) → ℝ
  | none => inc w z h - b
  | some p => (inc w (z+p.val.1) h - inc w (z+p.val.2) h) / ((n:ℝ)+1)

lemma shift_interval (l r h v : ℝ) : box l r (v-h) = box (l+h) (r+h) v := by
  simp only [box,le_sub_iff_add_le,sub_lt_iff_lt_add]

lemma stairs_score (n : ℕ) (σ : Signs C) (P : Finset Prime) (w : Weight) (z y : ℝ) :
    score P w z (fun v => stairs n σ (v-y)) =
    ∑ p : (↥C), sgn σ (some p) * score P w z (box (p.val.1+y) (p.val.2+y)) / (n+1:ℝ) := by
  simp only [score,stairs,shift_interval,← mul_div_assoc,mul_sum,Finset.sum_div]
  rw [sum_comm (s := P)]
  exact sum_congr rfl fun p _ => sum_congr rfl fun q _ => by ring

namespace Late

variable (s : Late h T) {z : ℝ} (r : R ≤ log T) (hz : z ∈ Set.Icc (T-R) T)

include s r hz

omit s in
lemma eval_box (w : Weight) {a b : ℝ} (lo : 0 ≤ a) (ab : a ≤ b) (hi : b ≤ 2*R) :
    score (strip T) w z (box a b) = cut w (z+b) - cut w (z+a) := by
  apply box_score w ab
  intro p i j
  apply mem_segment.mpr
  constructor <;> linarith only [lo,hi,hz.1,hz.2,r,i,j]

lemma response (t : Tree n 0 R C) (hr : h ≤ R) (σ : Signs C) (w : Weight) (b : ℝ) :
    score (strip T) w z (pulse n h σ) =
      b*sgn σ none + test (vector C n w h b z) σ := by
  have v : score (strip T) w z (box 0 h) = inc w z h := by
    rw [eval_box r hz w le_rfl s.sh.le (by linarith only [hr,s.sh]),add_zero,inc]
  have e : score (strip T) w z (pulse n h σ) =
      sgn σ none * score (strip T) w z (box 0 h) +
      (score (strip T) w z (fun u => stairs n σ (u-0)) -
       score (strip T) w z (fun u => stairs n σ (u-h))) := by
    simp only [score,pulse,mul_add,mul_sub,sum_add_distrib,sum_sub_distrib,sub_zero,mul_sum]
    congr 1
    exact sum_congr rfl (fun p _ => by ring)
  rw [e,v,stairs_score,stairs_score,← sum_sub_distrib,test,Fintype.sum_option]
  simp only [vector,add_zero]
  rw [show b*sgn σ none + (sgn σ none * (inc w z h-b) +
    ∑ p : (↥C), sgn σ (some p) *
      ((inc w (z+p.val.1) h-inc w (z+p.val.2) h)/((n:ℝ)+1))) =
      sgn σ none * inc w z h +
      ∑ p : (↥C), sgn σ (some p) *
        ((inc w (z+p.val.1) h-inc w (z+p.val.2) h)/((n:ℝ)+1)) by ring]
  congr 1
  apply sum_congr rfl
  intro p _
  obtain ⟨x,y,d⟩ := t.sub _ p.property
  rw [eval_box r hz w x y.le (by linarith only [d,x,y]),
    eval_box r hz w (add_nonneg x s.sh.le) (add_le_add y.le le_rfl) (by linarith only [d,hr]),
    inc,inc,add_assoc z p.val.1 h,add_assoc z p.val.2 h]
  ring

end Late

lemma probe_score (n : ℕ) (P : Finset Prime) (w : Weight) (z : ℝ)
    (B : ℝ → ℝ) (h α : ℝ) (σ : Signs C) :
    score P w z (probe B n h α σ) =
      (score P w z B + α*score P w z (pulse n h σ))/(1+α*sgn σ none) := by
  simp only [score,probe,← mul_div_assoc,mul_add,mul_sum,sum_add_distrib,← sum_div]
  congr 2
  exact sum_congr rfl (fun p _ => by ring)

lemma probe_pass {α c b ε : ℝ} {B : ℝ → ℝ} (s : Late h T) (p : BaseTest h T R c B)
    (t : Tree n 0 R C) (r : R ≤ log T) (hr : h ≤ R) (a : |α| = c)
    (w : Weight) {z : ℝ} (hz : z ∈ Set.Icc (T-R) T) (σ : Signs C)
    (ok : score (strip T) w z (probe B n h α σ) ≤ b+ε) :
    score (strip T) w z B + α*test (vector C n w h b z) σ ≤
      b + ε + ε*α*sgn σ none := by
  rw [probe_score,s.response r hz t hr σ w b,div_le_iff₀
    (lt_of_lt_of_le (by norm_num : (0:ℝ)<1/2) (price_pos p a σ))] at ok
  linarith only [ok]

#print axioms Late.eval_box
#print axioms Late.response
#print axioms probe_score
#print axioms probe_pass
end OrbArithmetic.Sharp
