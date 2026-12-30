import OrbLocal

/-!
## Installing an extra interval below all earlier ones

The strip appended at step j has log length 4d. Its backing slope
decreases from 1/4 toward 1/8. The retained positive gap pays for
the next tent's intercept on a factor-two neighborhood.
-/
noncomputable section
namespace OrbArithmetic.Windows
open Filter Real Topology NumberField FieldTarget
open OAI.NumberTheory.Transcendence.Tensor OAI.NumberTheory.Transcendence.Arith
open OAI.NumberTheory.ExtendedRiemannHypothesis
open Primes Activation Activation.High
set_option linter.concreteInstances false
set_option maxRecDepth 5000
set_option maxHeartbeats 950000

variable {K L A : Type} [Field K] [NumberField K] [Field A] [IsAlgClosed A]
  {n q d : ℕ} {P : ScaleParams} {s : Scale q P}
  {H : ColdPrice A} {i : K →+* A} {V : View Plane L} {S T : Sensors (𝓞 K) L}
  {z : Fin n → L → 𝓞 K} {B : Band} {a b h τ : ℝ}

open scoped Classical

theorem append_below (B : Band) {l r : ℝ} (hl : 0 < l) (hr : l < r)
    (below : ∀ x ∈ B.carrier, r < x) :
    ∃ C : Band, C.carrier = Set.Icc l r ∪ B.carrier ∧
      C.logLength = (log r - log l) + B.logLength := by
  have left : ∀ i ∈ B.intervals, r < i.1 :=
    fun i hi => below _ (B.interval_subset hi ⟨le_rfl,(B.lt i hi).le⟩)
  have absent : (l,r) ∉ B.intervals := fun h => (left _ h).not_ge hr.le
  let C : Band :=
    { intervals := insert (l,r) B.intervals
      pos := by
        intro i hi
        rcases Finset.mem_insert.mp hi with rfl | h
        · exact hl
        · exact B.pos i h
      lt := by
        intro i hi
        rcases Finset.mem_insert.mp hi with rfl | h
        · exact hr
        · exact B.lt i h
      separated := by
        intro i hi j hj ne
        rcases Finset.mem_insert.mp hi with rfl | hi <;>
          rcases Finset.mem_insert.mp hj with rfl | hj
        · exact (ne rfl).elim
        · exact .inl (left j hj).le
        · exact .inr (left i hi).le
        · exact B.separated i hi j hj ne }
  refine ⟨C,?_,?_⟩
  · ext x
    simp only [Band.mem_carrier,Set.mem_union,C,Finset.mem_insert]
    aesop
  · simp only [Band.logLength,C,Finset.sum_insert absent]

def ratio (d : ℕ) : ℝ := exp (-(4*d:ℝ))
def decay (j : ℕ) : ℝ := exp (-(j:ℝ))
def slope (j : ℕ) : ℝ := 1/8 + decay j / 8
def cut (d j : ℕ) (b : ℝ) : ℝ := ratio d * decay j * b / 32
def ask (d j : ℕ) (τ : ℝ) : ℝ := 8*d+20+4*j+2*τ

lemma ratio_pos (d : ℕ) : 0 < ratio d := exp_pos _
lemma ratio_lt (hd : 0 < d) : ratio d < 1 := exp_lt_one_iff.mpr (by simp; positivity)
lemma decay_pos (j : ℕ) : 0 < decay j := exp_pos _
lemma decay_one (j : ℕ) : decay j ≤ 1 := exp_le_one_iff.mpr (by simp)
lemma decay_next (j : ℕ) : decay (j+1) ≤ decay j / 2 := by
  unfold decay
  rw [Nat.cast_add,Nat.cast_one,neg_add,exp_add,exp_neg 1]
  have h1 : 2 ≤ exp 1 := by linarith only [add_one_le_exp 1]
  rw [← div_eq_mul_inv]
  gcongr
lemma slope_low (j : ℕ) : 1/8 ≤ slope j := by unfold slope; linarith only [decay_pos j]
lemma slope_high (j : ℕ) : slope j ≤ 1/4 := by unfold slope; linarith only [decay_one j]
lemma slope_fall (j : ℕ) : slope (j+1) ≤ slope j := by
  unfold slope
  linarith only [decay_pos j,decay_next j]

lemma cut_pos (d j : ℕ) (hb : 0 < b) : 0 < cut d j b := by
  unfold cut
  have := ratio_pos d
  have := decay_pos j
  positivity

lemma cut_le (hd : 0 < d) (j : ℕ) (hb : 0 < b) : cut d j b ≤ b := by
  have h := mul_le_mul_of_nonneg_right
    ((mul_le_of_le_one_left (decay_pos j).le (ratio_lt hd).le).trans (decay_one j)) hb.le
  unfold cut
  linarith

def strip (j : ℕ) (ha : 0 < a) (hb : 0 < b) : Tent :=
  Tent.straight ⟨slope j,-a⟩ ⟨-slope j,b⟩
    (by change 0 < slope j; linarith only [slope_low j])
    (by change -slope j < 0; linarith only [slope_low j])
    (neg_lt_zero.mpr ha) (by change -a < b; linarith)

lemma strip_value (j : ℕ) (ha : 0 < a) (hb : 0 < b) (x : ℝ) :
    (strip j ha hb).W x = min (slope j*x-a) (-slope j*x+b) := by
  simp [strip,Tent.W,sub_eq_add_neg]

lemma strip_window (j : ℕ) (ha : 0 < a) (hb : 0 < b) (hab : a ≤ b) :
    (strip j ha hb).Window a (9*b) b := by
  have h1 := mul_le_mul_of_nonneg_right (slope_high j) ha.le
  have h2 := mul_le_mul_of_nonneg_right (slope_low j) hb.le
  refine ⟨ha,by linarith,?_,?_,?_,?_⟩
  · simp only [strip,Tent.f_straight,Line.mk_apply]
    linarith
  · simp only [strip,Tent.f_straight,Tent.g_straight,Line.mk_apply]
    linarith
  · simp only [strip,Tent.g_straight,Line.mk_apply]
    linarith
  · intro x
    rw [strip_value,min_lt_iff]
    rcases le_or_gt (slope j*x) 0 with hx|hx
    · exact .inl (by linarith)
    · exact .inr (by linarith)

lemma strip_upper (j : ℕ) (ha : 0 < a) (hb : 0 < b) (x : ℝ) :
    (strip j ha hb).W x + a ≤ slope j * x := by
  rw [strip_value]
  linarith only [min_le_left (slope j*x-a) (-slope j*x+b)]

lemma strip_lower (d j : ℕ) (hb : 0 < b) {x y : ℝ}
    (hx : x ∈ Set.Icc (ratio d*b) b) (hy : 0 < y) (hnear : |log y - log x| ≤ log 2) :
    slope (j+1) * y ≤ (strip j (cut_pos d j hb) hb).W y := by
  have hx0 := (mul_pos (ratio_pos d) hb).trans_le hx.1
  have small : x ≤ 2*y := by
    rw [← log_le_log_iff hx0 (by positivity : 0 < 2*y),log_mul (by norm_num) hy.ne']
    linarith only [(abs_le.mp hnear).1]
  have big : y ≤ 2*x := by
    rw [← log_le_log_iff hy (by positivity : 0 < 2*x),log_mul (by norm_num) hx0.ne']
    linarith only [(abs_le.mp hnear).2]
  rw [strip_value,le_min_iff]
  constructor
  · have loss := mul_le_mul_of_nonneg_right (decay_next j) hy.le
    have margin := mul_le_mul_of_nonneg_left (hx.1.trans small) (decay_pos j).le
    unfold slope cut
    linarith only [loss,margin]
  · linarith only [big,hx.2,mul_le_mul_of_nonneg_right (slope_high j) hy.le,
      mul_le_mul_of_nonneg_right (slope_high (j+1)) hy.le]

#print axioms append_below
#print axioms strip_window
#print axioms strip_lower
end OrbArithmetic.Windows
