import QuaternionDirection

/- Complex measurements of the identity and two equal turns.
The arithmetic estimate is an explicit hypothesis of the integral test. -/
noncomputable section
namespace QuaternionComplex
open QuaternionDirection MeasureTheory

def pack (x y : ℝ) : ℂ := ⟨x, Real.sqrt 2 * y⟩

theorem energy (x y : ℝ) :
    Complex.normSq (pack x y) = x^2 + 2*y^2 := by
  rw [Complex.normSq_apply]
  simp only [pack]
  nlinarith only [congrArg (fun t : ℝ => t * y^2)
    (Real.sq_sqrt (show (0:ℝ) ≤ 2 by norm_num))]

theorem same_energy (x y : ℝ) :
    Quaternion.normSq (traceQ x y) = Complex.normSq (pack x y) := by
  rw [energy, Quaternion.normSq_def']
  simp only [traceQ]
  ring

/-- Left multiplication by this axis acts as complex i on the sample plane. -/
def axis : H := ⟨0,0,-Real.sqrt 2 / 2,Real.sqrt 2 / 2⟩

theorem quarter_turn (x y : ℝ) :
    axis * traceQ x y = traceQ (-Real.sqrt 2*y) (Real.sqrt 2*x/2) := by
  ext <;> simp [axis, traceQ] <;> ring

theorem intertwine (x y : ℝ) :
    pack (-Real.sqrt 2*y) (Real.sqrt 2*x/2) = Complex.I * pack x y := by
  apply Complex.ext
  · simp [pack]
  · simp [pack]
    nlinarith only [congrArg (fun t : ℝ => t * x)
      (Real.sq_sqrt (show (0:ℝ) ≤ 2 by norm_num))]

/-- d and e are the two split-field deviations, in degrees 24 and 8. -/
theorem split_energy (d e : ℝ) :
    Complex.normSq (pack d ((e-d)/2)) = e^2/3 + (e-3*d)^2/6 := by
  rw [energy]
  ring

theorem phase (w : ℂ) (hw : Complex.normSq w = 1) (x y : ℝ) :
    Complex.normSq (w * pack x y) = x^2 + 2*y^2 := by
  rw [map_mul, hw, one_mul, energy]

theorem pass {x y h : ℝ} (hp : 0 < h)
    (small : Complex.normSq (pack x y) < h^2) (f : H) (hf : f ≠ 0) :
    ¬ Large (traceQ (x-h) (y-h) * f) f 0 := by
  rw [directions _ _ _ hf]
  rw [energy] at small
  rintro (a|a)
  · nlinarith [sq_nonneg y]
  · nlinarith [sq_nonneg x]

/-- Simultaneous position for any finite family of samples.
The functions may be correlated. No regularity of the choice of frame is needed. -/
theorem common_position {α ι : Type*} [MeasurableSpace α] [Fintype ι]
    {μ : Measure α} {S : Set α} (hs : MeasurableSet S) (hm : μ S ≠ ⊤)
    (x y : ι → α → ℝ) {h : ℝ} (hp : 0 < h)
    (hi : IntegrableOn (fun t => ∑ i, Complex.normSq (pack (x i t) (y i t))) S μ)
    (budget : (∫ t in S, ∑ i, Complex.normSq (pack (x i t) (y i t)) ∂μ) <
      μ.real S * h^2) :
    ∃ t ∈ S, ∀ i : ι, ∀ f : H, f ≠ 0 →
      ¬ Large (traceQ (x i t-h) (y i t-h) * f) f 0 := by
  have ht : ∃ t ∈ S, (∑ i, Complex.normSq (pack (x i t) (y i t))) < h^2 := by
    by_contra! bad
    have lower := setIntegral_mono_on (integrableOn_const hm (C := h^2)) hi hs bad
    rw [setIntegral_const, smul_eq_mul] at lower
    exact budget.not_ge lower
  obtain ⟨t, hS, small⟩ := ht
  refine ⟨t,hS,fun i => pass hp (lt_of_le_of_lt ?_ small)⟩
  exact Finset.single_le_sum
    (f := fun j => Complex.normSq (pack (x j t) (y j t)))
    (fun j _ => Complex.normSq_nonneg _) (Finset.mem_univ i)

/- Each leaf is an open interval of constant prime membership, with its log width.
Endpoint values play no role. A fork represents a subdivision of the same window. -/
inductive Tree (ι : Type*) where
  | cell (width : ℝ) (x y : ι → ℝ)
  | fork (left right : Tree ι)

namespace Tree
variable {ι : Type*} [Fintype ι]

def valid : Tree ι → Prop
  | .cell w _ _ => 0 < w
  | .fork l r => l.valid ∧ r.valid

def slack (h : ℝ) : Tree ι → ℝ
  | .cell w x y => w * (h^2 - ∑ i, Complex.normSq (pack (x i) (y i)))
  | .fork l r => l.slack h + r.slack h

/-- Take the left child if it has positive slack, otherwise take the right. -/
def choose (h : ℝ) : Tree ι → (ι → ℝ) × (ι → ℝ)
  | .cell _ x y => (x,y)
  | .fork l r => if 0 < l.slack h then l.choose h else r.choose h

theorem recursive_pass (T : Tree ι) (ok : T.valid) {h : ℝ} (hp : 0 < h)
    (good : 0 < T.slack h) :
    ∀ i : ι, ∀ f : H, f ≠ 0 →
      ¬ Large (traceQ ((T.choose h).1 i - h) ((T.choose h).2 i - h) * f) f 0 := by
  induction T with
  | cell w x y =>
    change 0 < w at ok
    rw [slack] at good
    have small := sub_pos.mp (pos_of_mul_pos_right good ok.le)
    intro i
    apply pass hp
    rw [choose]
    exact lt_of_le_of_lt (Finset.single_le_sum
      (f := fun j => Complex.normSq (pack (x j) (y j)))
      (fun j _ => Complex.normSq_nonneg _) (Finset.mem_univ i)) small
  | fork l r left right =>
    rw [valid] at ok
    rw [slack] at good
    rw [choose]
    split
    · exact left ok.1 (by assumption)
    · exact right ok.2 (by linarith)

end Tree

/- Recover the price of switching from the two sides of the signed cylinder.
The equalities hold algebraically. Interpret w as nonnegative cell masses. -/
section Switch
variable {ι : Type*} [Fintype ι]

def total (w x : ι → ℝ) : ℝ := ∑ i, w i * x i

theorem switch_area (w x y : ι → ℝ) :
    total w (fun i => max (x i) (y i)) - max (total w x) (total w y) =
      min (total w (fun i => max (contrast (x i) (y i)) 0))
          (total w (fun i => max (-contrast (x i) (y i)) 0)) / 2 := by
  have side (a b : ι → ℝ) :
      total w (fun i => max (contrast (a i) (b i)) 0) =
        2 * (total w (fun i => max (a i) (b i)) - total w a) := by
    unfold total
    rw [← Finset.sum_sub_distrib, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    simp only [contrast]
    rcases le_total (a i) (b i) with h|h
    · rw [max_eq_right h, max_eq_left (by linarith : 0 ≤ 2*(b i-a i))]
      ring
    · rw [max_eq_left h, max_eq_right (by linarith : 2*(b i-a i) ≤ 0)]
      ring
  have neg (i : ι) : -contrast (x i) (y i) = contrast (y i) (x i) := by
    unfold contrast
    ring
  simp_rw [neg]
  rw [side x y, side y x, show (fun i => max (y i) (x i)) =
      (fun i => max (x i) (y i)) from funext fun i => max_comm _ _]
  rcases le_total (total w x) (total w y) with h|h
  · rw [max_eq_right h, min_eq_right (by linarith)]
    ring
  · rw [max_eq_left h, min_eq_left (by linarith)]
    ring

/-- Child totals a,b on the left and c,d on the right.
The first two arguments of each max are the competing labels. -/
theorem split_gain (a b c d : ℝ) :
    max a b + max c d - max (a+c) (b+d) =
      (|a-b| + |c-d| - |(a-b)+(c-d)|)/2 := by
  have mx (x y : ℝ) : max x y = (x+y+|x-y|)/2 := by
    rcases le_total x y with h|h
    · rw [max_eq_right h, abs_of_nonpos (sub_nonpos.mpr h)]
      ring
    · rw [max_eq_left h, abs_of_nonneg (sub_nonneg.mpr h)]
      ring
  rw [mx a b, mx c d, mx (a+c) (b+d), show a+c-(b+d) = (a-b)+(c-d) by ring]
  ring

/-- A bound for the two averages plus the smaller contrast area suffices.
All three quantities use the very same cells, normalization and weights. -/
theorem averaged_pass (w x y : ι → ℝ) (hw : ∀ i, 0 ≤ w i)
    (hn : ∑ i, w i = 1) {B h : ℝ}
    (hx : total w x ≤ B) (hy : total w y ≤ B)
    (room : B + min (total w (fun i => max (contrast (x i) (y i)) 0))
        (total w (fun i => max (-contrast (x i) (y i)) 0)) / 2 < h) :
    ∃ i, 0 < w i ∧ ∀ f : H, f ≠ 0 →
      ¬ Large (traceQ (x i-h) (y i-h) * f) f 0 := by
  rw [← switch_area] at room
  have small : total w (fun i => max (x i) (y i)) < h := by
    linarith only [max_le hx hy, room]
  have some : ∃ i, 0 < w i ∧ max (x i) (y i) < h := by
    by_contra! bad
    apply small.not_ge
    calc
      h = (∑ i, w i) * h := by rw [hn, one_mul]
      _ ≤ total w (fun i => max (x i) (y i)) := by
        rw [Finset.sum_mul, total]
        apply Finset.sum_le_sum
        intro i _
        rcases (hw i).eq_or_lt with he|hp
        · rw [← he, zero_mul, zero_mul]
        · exact mul_le_mul_of_nonneg_left (bad i hp) hp.le
  obtain ⟨i,wi,hi⟩ := some
  refine ⟨i,wi,fun f hf => ?_⟩
  rw [directions _ _ _ hf]
  obtain ⟨a,b⟩ := max_lt_iff.mp hi
  exact not_or.mpr ⟨not_le.mpr (sub_neg.mpr a), not_le.mpr (sub_neg.mpr b)⟩

end Switch

#print axioms averaged_pass

#print axioms switch_area
#print axioms split_gain

#print axioms Tree.recursive_pass
#print axioms energy
#print axioms same_energy
#print axioms quarter_turn
#print axioms intertwine
#print axioms split_energy
#print axioms phase
#print axioms pass
#print axioms common_position
end QuaternionComplex
