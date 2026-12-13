import ClassDistant
import ClassCollision

namespace CylinderBand
open MeasureTheory Set Real
noncomputable section

variable (S : Finset ℕ) (w : ℕ → ℝ) (a b l c : ℝ)

open Filter PrimeHorn FieldTarget.PrimePairs.ClassReadout
open scoped Classical
abbrev Label := ℕ × Kind
def labels : Finset Label :=
  ({1,5,7,11} : Finset ℕ) ×ˢ ({Kind.identity,Kind.swap,Kind.turn} : Finset Kind)
def size (i : Label) := i.2.size
def kindAt (P : PlaceChoices) (p : ℕ) : Kind :=
  if signedPrimeCoefficient P p = -2 then .identity else
  if signedPrimeCoefficient P p = 0 then .swap else .turn
def paintAt (P : PlaceChoices) (p : ℕ) : Label := (p%12,kindAt P p)
def sample (N : ℕ) :=
  (Finset.Icc 1 N).filter (fun p => Nat.Prime p ∧ p ≠ 23 ∧ unit12 p)

theorem sample_le (N : ℕ) : sample N ⊆ Finset.Icc 1 N := Finset.filter_subset _ _
theorem sample_unit (N : ℕ) : ∀ p ∈ sample N, unit12 p :=
  fun _ hp => (Finset.mem_filter.mp hp).2.2.2

theorem total_size : ∑ i ∈ labels, size i = 24 := by
  rw [labels, Finset.sum_product]
  norm_num [size,Kind.size]

theorem size_min (i : Label) : 1 ≤ size i := by
  rcases i with ⟨r,k⟩
  cases k <;> norm_num [size,Kind.size]

theorem paint_mem (P : PlaceChoices) {p : ℕ} (hp : unit12 p) : paintAt P p ∈ labels := by
  apply Finset.mem_product.mpr
  constructor
  · simpa [paintAt,unit12] using hp
  · change kindAt P p ∈ _
    cases kindAt P p <;> simp

theorem label_parts {i : Label} (hi : i ∈ labels) : unit12 i.1 ∧ i.1 % 12 = i.1 := by
  have hr := (Finset.mem_product.mp hi).1
  simp only [Finset.mem_insert,Finset.mem_singleton] at hr
  unfold unit12
  omega

theorem weight_match (P : PlaceChoices) {i : Label} (hi : i ∈ labels) :
    lane primeFactor (paintAt P) size i = classWeight P i.1 i.2 := by
  funext p
  have h : paintAt P p = i ↔ selected P i.1 i.2 p := by
    have hr := (label_parts hi).2
    rcases i with ⟨r,k⟩
    change r%12=r at hr
    cases k <;> rcases possible P p with h|h|h <;>
      norm_num [selected,paintAt,kindAt,h,Kind.mark,hr]
  simp only [lane,classWeight,h,size]

/-- One scalar statistic for all twelve normalized classes. -/
def test (P : PlaceChoices) (N H : ℕ) (T R l : ℝ) :=
  collision (sample N) primeFactor (T-2*R) (T+2*R) l (1/24) labels (paintAt P) size H

theorem dominates (P : PlaceChoices) (N H : ℕ) (T R l : ℝ) {i : Label} (hi : i ∈ labels) :
    size i * energy (sample N) (classWeight P i.1 i.2) (T-2*R) (T+2*R) l (1/24) ≤
    test P N H T R l + 24*shortCost H N := by
  unfold test
  rw [← weight_match P hi,← total_size]
  apply one_le_collision _ _ _ _ _ _ _ _ _ H N (sample_le N)
    (fun p hp => paint_mem P (sample_unit N p hp)) (fun j _ => size_min j) _ hi
  intro j hj p hp
  rw [weight_match P hj]
  exact class_bound P j.1 j.2 (Finset.mem_Icc.mp (sample_le N hp)).1

/-- An upper test below threshold rules out persistent excess for every
class and every measurable translated band. The escaping visit may depend
on the class and the band. -/
theorem all_escape {δ η B l : ℝ} (hη : 0 ≤ η) (hgap : η < 2*δ)
    (hB : 0 < B) (hl : 0 < l) :
    ∀ᶠ T : ℝ in atTop, ∀ (P : PlaceChoices) (N H : ℕ) (R : ℝ),
      log N ≤ 2*T → (H:ℝ) ≤ exp (η*T) →
      B * test P N H T R l ≤ l^2/2 * exp (2*δ*T) →
      ∀ i ∈ labels, ∀ E : Set ℝ, MeasurableSet E → E ⊆ Icc (T-2*R) (T+2*R) →
        volume.real E ≤ B → ∃ u ∈ Icc 0 l,
          decoded (sample N) P i.1 i.2 (masked l E u) < B*(1/24)+gap T R δ := by
  filter_upwards [negligible hη hgap (show 0 < B*24 by positivity)
    (show 0 < l^2/4 by positivity)] with T ht
  intro P N H R hn hh htest i hi E hE hsub hb
  by_contra! h
  have hp := (forced_scale (sample N) (classWeight P i.1 i.2) l (1/24) T R δ
    hE hsub hl.le (by norm_num) hB hb (fun u hu => by
      rw [← decoded_dilation _ _ _ _ _ (label_parts hi).1 (sample_unit N)]
      exact h u hu)).2
  have hd := dominates P N H T R l hi
  have hi' := le_mul_of_one_le_left (nonneg_energy (sample N) (classWeight P i.1 i.2)
    (T-2*R) (T+2*R) l (1/24)) (size_min i)
  linarith only [hp,mul_le_mul_of_nonneg_left (hi'.trans hd) hB.le,ht H N hn hh,
    htest,mul_pos (sq_pos_of_pos hl) (exp_pos (2*δ*T))]

end
end CylinderBand

#print axioms CylinderBand.sample_le
#print axioms CylinderBand.sample_unit
#print axioms CylinderBand.total_size
#print axioms CylinderBand.size_min
#print axioms CylinderBand.paint_mem
#print axioms CylinderBand.label_parts
#print axioms CylinderBand.weight_match
#print axioms CylinderBand.dominates
#print axioms CylinderBand.all_escape
