import GreenOperators
import GreenOverlap
import GreenCentered

/-! A shared source can have several occurrences in an ordered multiplication.
Restricting the visible tags and identifying their sources are different maps.
These results concern finite words and their square-free coefficients. -/
noncomputable section
namespace GreenProjection
open Finset RecursivePaint GreenPaint

variable {ι R : Type} [DecidableEq ι]

/-- Keep exactly the coefficients whose entire support is visible. -/
def project [Zero R] (s : Finset ι) (X : Finset ι → R) (u : Finset ι) : R :=
  if u ⊆ s then X u else 0

theorem nest [Zero R] (s t : Finset ι) (X : Finset ι → R) :
    project s (project t X) = project (s ∩ t) X := by
  funext u
  by_cases h : u ⊆ s <;> simp [project, subset_inter_iff, h]

/-- A read factors through a restricted record exactly when it is unchanged
by that restriction. The criterion also works for nonlinear reads. -/
theorem factors [Zero R] {Y : Type} (s : Finset ι) (f : (Finset ι → R) → Y) :
    (∃ g : (Finset ι → R) → Y, ∀ X, f X = g (project s X)) ↔
      ∀ X, f X = f (project s X) := by
  constructor
  · rintro ⟨g, h⟩ X
    rw [h X, h (project s X), nest, inter_self]
  · exact fun h => ⟨f, h⟩

/-- Different routes through the parent projections agree on the
coefficients supported in their common part. -/
theorem common [Zero R] {s t u : Finset ι} (X : Finset ι → R)
    (hs : u ⊆ s) (ht : u ⊆ t) :
    project u (project s X) = project u (project t X) := by
  rw [nest, nest, inter_eq_left.mpr hs, inter_eq_left.mpr ht]

/-- A strict rank on dependencies excludes every nonempty return path. -/
theorem no_return {V : Type} (edge : V → V → Prop) (rank : V → ℕ)
    (step : ∀ x y, edge x y → rank y < rank x) (v : V) :
    ¬ Relation.TransGen edge v v := by
  have dec {a b : V} (h : Relation.TransGen edge a b) : rank b < rank a := by
    induction h with
    | single e => exact step _ _ e
    | tail _ e ih => exact lt_trans (step _ _ e) ih
  exact fun h => (lt_irrefl _ (dec h))

section Words
variable [Fintype ι] [Semiring R]

/-- Projecting the coefficients of a painted word has the same effect as
painting only the visible occurrences, in their original order. -/
theorem project_word (d : ι → ℕ) (q : ι → R) (l : List ι) (hl : l.Nodup)
    (s : Finset ι) :
    project s (coeff d (word d q l)) =
      coeff d (word d q (l.filter (fun i => i ∈ s))) := by
  funext u
  rw [project, coeff_word d q l hl, coeff_word d q _ (hl.filter _)]
  have support : (l.filter (fun i => i ∈ s)).toFinset = l.toFinset ∩ s := by
    ext i
    simp
  simp only [support, subset_inter_iff]
  by_cases h : u ⊆ s
  · have same : (l.filter (fun i => i ∈ s)).filter (fun i => i ∈ u) =
        l.filter (fun i => i ∈ u) := by
      rw [List.filter_filter]
      apply List.filter_congr
      intro i _
      by_cases hi : i ∈ u
      · simp [hi, h hi]
      · simp [hi]
    simp [h, same]
  · simp [h]

/-- Any number of distinct occurrences of one shared input give its power
in the mixed coefficient. Creating the word already performs multiplication. -/
theorem shared_power (d : ι → ℕ) (ns : List ℕ) (x : R) (l : List ι) (hl : l.Nodup) :
    coeff d (unwrap _ ns (wrap (word d (fun _ => x) l) ns)) l.toFinset =
      x ^ l.length := by
  rw [roundtrip, coeff_word d _ l hl, ite_eq_left (Subset.refl _)]
  have same : l.filter (fun i => i ∈ l.toFinset) = l := by
    apply List.filter_eq_self.mpr
    intro i hi
    simpa using hi
  rw [same]
  simp [List.map_const']

end Words

/-- Blend the shared observations with a partition of unity on the original
tags. Different branches may assign zero share to different tags. -/
theorem shared_cost {κ : Type} [Fintype ι] (d : ι → ℕ) (ns : List ℕ)
    (q : ι → H) (l : List ι) (hl : l.Nodup) (g : Finset κ) (w : κ → ι → ℝ)
    (hw : ∀ j ∈ g, ∀ i ∈ l.toFinset, 0 ≤ w j i)
    (one : ∀ i ∈ l.toFinset, (∑ j ∈ g, w j i) = 1) :
    let f := nets d ns (wrap (word d q l) ns)
    GreenJoin.cost l.toFinset (fun i => (q i).re) =
      (∑ j ∈ g, GreenJoin.cost l.toFinset (fun i => w j i * f i)) +
        GreenJoin.cost g (fun j => ∑ i ∈ l.toFinset, w j i * f i) := by
  intro f
  rw [← GreenOverlap.fractional_cover l.toFinset g f w hw one]
  have same : ∀ i ∈ l.toFinset, (q i).re = f i := fun i hi =>
    (read_nets d ns q l hl (List.mem_toFinset.mp hi)).symm
  rw [GreenJoin.cost, GreenJoin.cost, sum_congr rfl same,
    sum_congr rfl (fun i hi => congrArg abs (same i hi))]

/-- Price the selected cells directly from a larger painted record. The
assumption on real components is imposed only on the selected cells. -/
theorem projected_bound {κ : Type} [Fintype ι] (d : ι → ℕ) (ns : List ℕ)
    (q : ι → H) (l : List ι) (hl : l.Nodup) (s : Finset ι) (hs : s ⊆ l.toFinset)
    (r : Finset κ) (h : ι → ℝ) (w : κ → ι → ℝ) (c : κ → ℝ)
    (hh : ∀ i ∈ s, 0 ≤ h i) (ht : 0 < ∑ i ∈ s, h i)
    (hw : ∀ p ∈ r, ∀ i ∈ s, 0 ≤ w p i ∧ w p i ≤ h i)
    (hq : ∀ i ∈ s, (q i).re = ∑ p ∈ r, c p * w p i) :
    let X := coeff d (unwrap _ ns (wrap (word d q l) ns))
    let W := fun p => ∑ i ∈ s, w p i
    GreenJoin.cost s (fun i => (project s X {i}).re) ≤
      ∑ p ∈ r, |c p| * W p * (1 - W p / (∑ i ∈ s, h i)) := by
  intro X W
  have same : ∀ i ∈ s, (project s X {i}).re = ∑ p ∈ r, c p * w p i := by
    intro i hi
    rw [project, ite_eq_left (singleton_subset_iff.mpr hi)]
    exact (read_nets d ns q l hl (List.mem_toFinset.mp (hs hi))).trans (hq i hi)
  have bound := GreenCentered.centered s r h w c hh ht hw
  refine le_trans ?_ (bound.1.trans bound.2)
  rw [GreenJoin.cost, GreenJoin.cost, sum_congr rfl same,
    sum_congr rfl (fun i hi => congrArg abs (same i hi))]

/-- On ordinary Hamilton coefficients, two successive powers and two real
invariants suffice for a further step. No claim about the enclosing matrices. -/
theorem quaternion_step (q : H) (n : ℕ) :
    q ^ (n + 2) = (↑(2 * q.re) : H) * q ^ (n + 1) -
      (↑(Quaternion.normSq q) : H) * q ^ n := by
  have e : q ^ 2 = (↑(2 * q.re) : H) * q - (↑(Quaternion.normSq q) : H) := by
    rw [← Quaternion.self_add_star' q, add_mul, Quaternion.star_mul_self, add_sub_cancel_right, sq]
  rw [show n + 2 = 2 + n by omega, pow_add, e, sub_mul, mul_assoc,
    show n + 1 = 1 + n by omega, pow_add, pow_one]

theorem pure_cube (q : H) (h : q.re = 0) :
    q ^ 3 = -(↑(Quaternion.normSq q) : H) * q := by
  simpa [h, neg_mul] using quaternion_step q 1

#print axioms projected_bound
#print axioms quaternion_step
#print axioms pure_cube
#print axioms nest
#print axioms factors
#print axioms common
#print axioms no_return
#print axioms project_word
#print axioms shared_power
#print axioms shared_cost
end GreenProjection
