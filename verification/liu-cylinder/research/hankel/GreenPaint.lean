import RecursivePaint
import GreenJoin

/-!
Arbitrarily many fresh enclosing marks and the real price gap of a shared
choice. All lists and families here are finite. The gap is a difference
of maxima over assignments, with additive prices for each assignment.
-/
noncomputable section
namespace GreenPaint
open RecursivePaint Finset

abbrev Layer (n : ℕ) (A : Type) := Paint (fun _ : Unit => n) A

/-- A list of orders minus two, innermost layer first. -/
def Tower (A : Type) : List ℕ → Type
  | [] => A
  | n :: ns => Tower (Layer n A) ns

def wrap {A : Type} [Semiring A] (x : A) : (ns : List ℕ) → Tower A ns
  | [] => x
  | n :: ns => wrap (stroke (fun _ : Unit => n) () x) ns

def unwrap (A : Type) [Semiring A] : (ns : List ℕ) → Tower A ns → A
  | [] => fun x => x
  | n :: ns => fun x => coeff (fun _ : Unit => n) (unwrap (Layer n A) ns x) {()}

theorem roundtrip {A : Type} [Semiring A] (x : A) (ns : List ℕ) :
    unwrap A ns (wrap x ns) = x := by
  induction ns generalizing A with
  | nil => rfl
  | cons n ns ih =>
    change coeff (fun _ : Unit => n)
      (unwrap (Layer n A) ns (wrap (stroke (fun _ : Unit => n) () x) ns)) {()} = x
    rw [ih, read_stroke]

variable {ι : Type}

/-- A choice for each block. A constant function enforces a common side. -/
def score (s : Finset ι) (A B : ι → ℝ) (f : ι → Bool) :=
  ∑ i ∈ s, if f i then A i else B i

theorem free_best (s : Finset ι) (A B : ι → ℝ) :
    IsGreatest (Set.range (score s A B)) (∑ i ∈ s, max (A i) (B i)) := by
  constructor
  · refine ⟨fun i => decide (B i ≤ A i), ?_⟩
    apply sum_congr rfl
    intro i _
    rcases le_total (B i) (A i) with h|h
    · simp [h]
    · by_cases h' : B i ≤ A i
      · simp [h']
      · simp [h', max_eq_right h]
  · rintro _ ⟨f, rfl⟩
    apply sum_le_sum
    intro i _
    split
    · exact le_max_left _ _
    · exact le_max_right _ _

theorem shared_best (s : Finset ι) (A B : ι → ℝ) :
    IsGreatest (Set.range (fun b : Bool => score s A B (fun _ => b)))
      (max (∑ i ∈ s, A i) (∑ i ∈ s, B i)) := by
  constructor
  · rcases le_total (∑ i ∈ s, B i) (∑ i ∈ s, A i) with h|h
    · exact ⟨true, by simp [score, max_eq_left h]⟩
    · exact ⟨false, by simp [score, max_eq_right h]⟩
  · rintro _ ⟨b, rfl⟩
    cases b <;> simp [score]

/-- The two prices may have arbitrary common overhead in any block. -/
theorem gap (s : Finset ι) (A B : ι → ℝ) :
    (∑ i ∈ s, max (A i) (B i)) - max (∑ i ∈ s, A i) (∑ i ∈ s, B i) =
      GreenJoin.cost s (fun i => A i - B i) := by
  have mx (a b : ℝ) : max a b = a+b-min a b := by
    linarith [min_add_max a b]
  simp only [mx, sum_sub_distrib, sum_add_distrib]
  rw [GreenJoin.block_min]
  ring

variable [Fintype ι] [DecidableEq ι]
abbrev H := Quaternion ℝ

/-- Project only after recovering each weighted block from the enclosing marks. -/
def nets (d : ι → ℕ) (ns : List ℕ) (X : Tower (Paint d H) ns) (i : ι) : ℝ :=
  (coeff d (unwrap (Paint d H) ns X) {i}).re

theorem read_nets (d : ι → ℕ) (ns : List ℕ) (q : ι → H) (l : List ι)
    (h : l.Nodup) {i : ι} (hi : i ∈ l) :
    nets d ns (wrap (word d q l) ns) i = (q i).re := by
  rw [nets, roundtrip, read_word d q l h hi]

theorem read_mixed (d : ι → ℕ) (ns : List ℕ) (q : ι → H) (l : List ι)
    (h : l.Nodup) (s : Finset ι) (hs : s ⊆ l.toFinset) :
    coeff d (unwrap (Paint d H) ns (wrap (word d q l) ns)) s =
      ((l.filter (fun j => j ∈ s)).map q).prod := by
  rw [roundtrip, coeff_word d q l h, ite_eq_left hs]

/-- The full-window joining cost is recovered from the high-order record.
The hypothesis concerns the two underlying prices, before taking maxima. -/
theorem painted_gap (d : ι → ℕ) (ns : List ℕ) (q : ι → H) (l : List ι)
    (h : l.Nodup) (A B : ι → ℝ) (hq : ∀ i ∈ l, (q i).re = A i - B i) :
    GreenJoin.cost l.toFinset (nets d ns (wrap (word d q l) ns)) =
      (∑ i ∈ l.toFinset, max (A i) (B i)) -
        max (∑ i ∈ l.toFinset, A i) (∑ i ∈ l.toFinset, B i) := by
  have eq : ∀ i ∈ l.toFinset, nets d ns (wrap (word d q l) ns) i = A i - B i := by
    intro i hi
    have hm := List.mem_toFinset.mp hi
    exact (read_nets d ns q l h hm).trans (hq i hm)
  rw [gap, GreenJoin.cost, GreenJoin.cost, sum_congr rfl eq,
    sum_congr rfl (fun i hi => congrArg abs (eq i hi))]

#print axioms roundtrip
#print axioms free_best
#print axioms shared_best
#print axioms gap
#print axioms read_nets
#print axioms read_mixed
#print axioms painted_gap
end GreenPaint
