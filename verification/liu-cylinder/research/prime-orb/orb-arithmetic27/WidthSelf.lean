import WidthThree

/-! ## A split prime supplies a tag from the very tent being lowered -/
noncomputable section
namespace OrbArithmetic.Width
open Filter Real Topology NumberField FieldTarget
open OAI.NumberTheory.Transcendence.Tensor OAI.NumberTheory.Transcendence.Arith
open OAI.NumberTheory.ExtendedRiemannHypothesis
open Primes Activation Activation.High
set_option linter.concreteInstances false
set_option maxRecDepth 5000
set_option maxHeartbeats 950000
open OrbArithmetic.Windows
open scoped Classical

variable {K L A : Type} [Field K] [NumberField K] [Field A] [IsAlgClosed A]
  {n q d : ℕ} {P : ScaleParams} {s : Scale q P}
  {H : ColdPrice A} {i : K →+* A} {V : View Plane L} {S T : Sensors (𝓞 K) L}
  {z : Fin n → L → 𝓞 K} {B : Band} {a b h τ : ℝ}
variable {j m : ℕ} {w x y c t p : ℝ}

lemma cut_window (ha : 0 < a) (hb : 0 < b) (hab : a ≤ b) (hx : 0 ≤ x) (h : a+x ≤ b) :
    ((broad ha hb).lower x).Window (a+x) (200*b) b := by
  refine ⟨by positivity,by linarith,?_,?_,?_,?_⟩
  · rw [Tent.f_lower,max_eq_left hx]
    simp only [broad,Tent.f_straight,Line.mk_apply]
    linarith
  · rw [Tent.f_lower,Tent.g_lower]
    simp only [broad,Tent.f_straight,Tent.g_straight,Line.mk_apply]
    linarith
  · rw [Tent.g_lower,max_eq_left hx]
    simp only [broad,Tent.g_straight,Line.mk_apply]
    linarith
  · intro s
    rw [Tent.W_lower,max_eq_left hx]
    linarith only [hx,(broad_window ha hb hab).bound s]

lemma flat (ha : 0 < a) (hb : 0 < b) (hx : 0 ≤ x) (y : ℝ) :
    ((broad ha hb).lower x).W y + (a+x)/2 ≤ 1/100*y := by
  rw [Tent.W_lower,max_eq_left hx,broad_value]
  linarith only [ha,hx,min_le_left (1/100*y-a) (-1/100*y+b)]

lemma own (ha : 0 < a) (hb : 0 < b) (hx : 0 ≤ x) (hp : 2 ≤ p) (low : p*y ≤ b) :
    ((broad ha hb).lower x).W y + (a+x)/2 ≤ ((broad ha hb).lower x).W (p*y) / p := by
  have pp : 0 < p := by linarith
  have lhs : ((broad ha hb).lower x).W y + (a+x)/2 ≤ 1/100*y - (a+x)/2 := by
    rw [Tent.W_lower,max_eq_left hx,broad_value]
    linarith only [min_le_left (1/100*y-a) (-1/100*y+b)]
  refine lhs.trans ((le_div_iff₀ pp).mpr ?_)
  rw [Tent.W_lower,max_eq_left hx,broad_value]
  have room := mul_le_mul_of_nonneg_left hp (show 0 ≤ a+x by positivity)
  rw [le_sub_iff_add_le,le_min_iff]
  constructor <;> linarith only [ha,hb,low,room]

lemma doubled (hc : 0 < c) (hy : 0 < y) (near : |log y - log c| ≤ log 2) :
    y ≤ 2*c := by
  rw [← log_le_log_iff hy (by positivity),log_mul (by norm_num) hc.ne']
  linarith only [(abs_le.mp near).2]

lemma split_here (st : Stock K w) {b : ℝ} (m : ℕ) {c : ℝ} (hc : 0 < c) :
    ∃ P : Finset Nat.Primes, (∀ p ∈ P, (p.val:ℝ)*(2*c) ≤ b) ∧
      (if c ≤ b/w^m then (m:ℝ) else 0) ≤ ∑ p ∈ P, primeWeight (1 : Gal(K/ℚ)) p := by
  split_ifs with h
  · obtain ⟨P,hP,pay⟩ := st.2 m
    have wp := (exp_pos 2).trans_le st.1
    have cm := (le_div_iff₀ (pow_pos wp m)).mp h
    refine ⟨P,fun p hp => ?_,pay⟩
    linarith only [cm,mul_le_mul_of_nonneg_left (hP p hp) hc.le]
  · exact ⟨∅,by simp⟩

#print axioms cut_window
#print axioms flat
#print axioms own
#print axioms split_here
end OrbArithmetic.Width
