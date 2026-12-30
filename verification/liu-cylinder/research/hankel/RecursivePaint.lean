import Mathlib

/-!
Independent marks of finite and possibly unequal orders. Each axis is a
truncated shift. The coefficients may be noncommutative, including Hamilton
quaternions or the matrices produced by an earlier level of this construction.
The marks commute with every painted monomial.
-/
noncomputable section
namespace RecursivePaint
open Finset
variable {ι R : Type} [Fintype ι] [DecidableEq ι] [Semiring R]

/-- The order of axis i is d i + 2, so that every first-order mark survives. -/
abbrev Grid (d : ι → ℕ) := (i : ι) → Fin (d i + 2)
abbrev Paint (d : ι → ℕ) (R : Type) := Matrix (Grid d) (Grid d) R

variable (d : ι → ℕ)

def term (e : ι → ℕ) (x : R) : Paint d R :=
  Matrix.of fun a b => if ∀ i, (a i).val + e i = (b i).val then x else 0

theorem times (e f : ι → ℕ) (x y : R) :
    term d e x * term d f y = term d (e + f) (x*y) := by
  ext a b : 1
  rw [Matrix.mul_apply]
  by_cases h : ∀ i, (a i).val + e i < d i + 2
  · let m : Grid d := fun i => ⟨(a i).val + e i, h i⟩
    rw [sum_eq_single_of_mem m (mem_univ _)]
    · simp [term, m, Nat.add_assoc]
    · intro c _ hc
      have hn : ¬ ∀ i, (a i).val + e i = (c i).val := by
        intro he
        exact hc (funext fun i => Fin.ext (he i).symm)
      simp [term, hn]
  · have bad (c : Grid d) : ¬ ∀ i, (a i).val + e i = (c i).val := by
      intro he
      exact h fun i => (he i).symm ▸ (c i).isLt
    have miss : ¬ ∀ i, (a i).val + (e+f) i = (b i).val := by
      intro he
      apply h
      intro i
      have hi := he i
      have hb := (b i).isLt
      simp only [Pi.add_apply] at hi
      omega
    rw [sum_eq_zero (fun c _ => by simp [term, bad c])]
    exact (ite_eq_right miss).symm

omit [DecidableEq ι] in
theorem term_one : term d 0 (1 : R) = 1 := by
  ext a b : 1
  have same : (∀ i, (a i).val + (0 : ι → ℕ) i = (b i).val) ↔ a = b := by
    simp only [Pi.zero_apply, add_zero, ← Fin.ext_iff, funext_iff]
  rw [Matrix.one_apply]
  exact if_congr same rfl rfl

omit [DecidableEq ι] in
theorem term_zero (e : ι → ℕ) (x : R) :
    term d e x = 0 ↔ (∃ i, d i + 2 ≤ e i) ∨ x = 0 := by
  constructor
  · intro h
    by_cases he : ∃ i, d i + 2 ≤ e i
    · exact Or.inl he
    push Not at he
    let b : Grid d := fun i => ⟨e i, he i⟩
    have entry := congrArg (fun M : Paint d R => M 0 b) h
    exact Or.inr (by simpa [term, b] using entry)
  · rintro (⟨i, hi⟩ | rfl)
    · ext a b : 1
      have miss : ¬ ∀ j, (a j).val + e j = (b j).val := by
        intro eq
        have := eq i
        have := (b i).isLt
        omega
      exact ite_eq_right miss
    · ext a b : 1
      simp [term]

def axis (i : ι) : ι → ℕ := fun j => if j = i then 1 else 0

def mark (i : ι) : Paint d R := term d (axis i) 1

theorem central (i : ι) (e : ι → ℕ) (x : R) :
    Commute (mark d i) (term d e x) := by
  unfold Commute SemiconjBy mark
  rw [times, times, one_mul, mul_one, add_comm]

theorem mark_power (i : ι) (k : ℕ) :
    (mark d i : Paint d R)^k = term d (fun j => if j = i then k else 0) 1 := by
  induction k with
  | zero => simp only [pow_zero, ite_self]; exact (term_one d).symm
  | succ k ih =>
    rw [pow_succ, ih, mark, times, one_mul]
    congr 1
    funext j
    by_cases h : j = i <;> simp [axis, h]

theorem exact_order [Nontrivial R] (i : ι) (k : ℕ) :
    (mark d i : Paint d R)^k = 0 ↔ d i + 2 ≤ k := by
  rw [mark_power, term_zero]
  simp only [one_ne_zero, or_false]
  constructor
  · rintro ⟨j, hj⟩
    by_cases h : j = i
    · subst j; simpa using hj
    · simp [h] at hj
  · intro h
    exact ⟨i, by simpa using h⟩

/-- A square-free exponent reads a subset of the axes. -/
def bit (s : Finset ι) : Grid d :=
  fun i => ⟨if i ∈ s then 1 else 0, by split <;> omega⟩

def coeff (M : Paint d R) (s : Finset ι) := M 0 (bit d s)

theorem coeff_one (s : Finset ι) :
    coeff d (1 : Paint d R) s = if s = ∅ then 1 else 0 := by
  rw [coeff, Matrix.one_apply]
  have eq : (0 : Grid d) = bit d s ↔ s = ∅ := by
    constructor
    · intro h
      apply eq_empty_iff_forall_notMem.mpr
      intro i hi
      have e := congrArg Fin.val (congrFun h i)
      simp [bit, hi] at e
    · rintro rfl
      funext i
      apply Fin.ext
      simp [bit]
  exact if_congr eq rfl rfl

theorem coeff_mul_term (M : Paint d R) (i : ι) (x : R) (s : Finset ι) :
    coeff d (M * term d (axis i) x) s =
      if i ∈ s then coeff d M (s.erase i) * x else 0 := by
  rw [coeff, Matrix.mul_apply]
  by_cases hi : i ∈ s
  · rw [ite_eq_left hi, sum_eq_single_of_mem (bit d (s.erase i)) (mem_univ _)]
    · have hit : ∀ j, (bit d (s.erase i) j).val + axis i j = (bit d s j).val := by
        intro j
        by_cases h : j = i <;> simp [bit, axis, h, hi]
      rw [term, Matrix.of_apply, ite_eq_left hit]
      rfl
    · intro b _ hb
      have miss : ¬ ∀ j, (b j).val + axis i j = (bit d s j).val := by
        intro h
        apply hb
        funext j
        apply Fin.ext
        have e := h j
        by_cases hj : j = i
        · subst j
          simp [bit, axis, hi] at e ⊢
          exact e
        · simpa [bit, axis, hj] using e
      simp [term, miss]
  · rw [ite_eq_right hi]
    apply sum_eq_zero
    intro b _
    have miss : ¬ ∀ j, (b j).val + axis i j = (bit d s j).val := by
      intro h
      have e := h i
      simp [bit, axis, hi] at e
    simp [term, miss]

/-- Each position is tagged once. Its own coefficient can already be paint. -/
def stroke (i : ι) (x : R) : Paint d R := 1 + term d (axis i) x

def word (q : ι → R) (l : List ι) : Paint d R :=
  (l.map (fun i => stroke d i (q i))).prod

theorem append (q : ι → R) (l r : List ι) :
    word d q (l ++ r) = word d q l * word d q r := by
  simp [word]

theorem coeff_step (M : Paint d R) (i : ι) (x : R) (s : Finset ι) :
    coeff d (M * stroke d i x) s =
      coeff d M s + if i ∈ s then coeff d M (s.erase i) * x else 0 := by
  rw [stroke, mul_add, mul_one]
  unfold coeff
  rw [Matrix.add_apply]
  exact congrArg (fun z => M 0 (bit d s) + z) (coeff_mul_term d M i x s)

/-- A subset of distinct occurrence tags reads exactly the product of those
coefficients, in the order in which they were painted. -/
theorem coeff_word (q : ι → R) (l : List ι) (h : l.Nodup) (s : Finset ι) :
    coeff d (word d q l) s =
      if s ⊆ l.toFinset then ((l.filter (fun j => j ∈ s)).map q).prod else 0 := by
  induction l using List.reverseRecOn generalizing s with
  | nil => simp [word, coeff_one]
  | append_singleton l i ih =>
    have hn : i ∉ l ∧ l.Nodup := by
      rw [List.nodup_append_comm] at h
      simpa using h
    have hs : (l ++ [i]).toFinset = insert i l.toFinset := by
      ext j
      simp
    rw [append, show word d q [i] = stroke d i (q i) by simp [word], coeff_step, hs,
      ih hn.2, ih hn.2, List.filter_append]
    by_cases hit : i ∈ s
    · have absent : ¬ s ⊆ l.toFinset := fun sub => hn.1 (List.mem_toFinset.mp (sub hit))
      have same : l.filter (fun j => j ∈ s.erase i) = l.filter (fun j => j ∈ s) := by
        apply List.filter_congr
        intro j hj
        have ne : j ≠ i := by rintro rfl; exact hn.1 hj
        simp [ne]
      rw [ite_eq_right absent, ite_eq_left hit, same]
      simp only [subset_insert_iff]
      by_cases sub : s.erase i ⊆ l.toFinset <;> simp [hit, sub]
    · simp [hit, subset_insert_iff_of_notMem hit]

/-- Reading one marked occurrence recovers its entire payload. -/
theorem read_word (q : ι → R) (l : List ι) (h : l.Nodup) {i : ι} (hi : i ∈ l) :
    coeff d (word d q l) {i} = q i := by
  rw [coeff_word d q l h, ite_eq_left (singleton_subset_iff.mpr (List.mem_toFinset.mpr hi))]
  have eq : l.filter (fun j => j ∈ ({i} : Finset ι)) = [i] := by
    apply List.perm_singleton.mp
    apply (List.perm_ext_iff_of_nodup (h.filter _) (by simp)).mpr
    intro a
    simp only [List.mem_filter, decide_eq_true_eq, mem_singleton, List.mem_singleton]
    exact ⟨fun ha => ha.2, fun ha => ⟨ha.symm ▸ hi, ha⟩⟩
  rw [eq]
  simp

theorem word_injective (l : List ι) (h : l.Nodup) (all : ∀ i, i ∈ l) :
    Function.Injective (fun q : ι → R => word d q l) := by
  intro q q' e
  funext i
  exact (read_word d q l h (all i)).symm.trans
    ((congrArg (fun A => coeff d A {i}) e).trans (read_word d q' l h (all i)))

/-- A fresh mark contains the entire inner element, even if that element is
itself an ordered product of marked matrices. -/
theorem read_stroke (i : ι) (x : R) : coeff d (stroke d i x) {i} = x := by
  have h := read_word d (fun _ => x) [i] (by simp) (i := i) (by simp)
  simpa [word] using h

theorem nested {κ : Type} [Fintype κ] [DecidableEq κ] (e : κ → ℕ)
    (parent : κ) (q : ι → R) (l : List ι) (h : l.Nodup) (s : Finset ι) :
    coeff d (coeff e (stroke e parent (word d q l)) {parent}) s =
      if s ⊆ l.toFinset then ((l.filter (fun j => j ∈ s)).map q).prod else 0 := by
  rw [read_stroke, coeff_word d q l h]

#print axioms coeff_word
#print axioms read_word
#print axioms word_injective
#print axioms read_stroke
#print axioms nested
#print axioms times
#print axioms term_one
#print axioms term_zero
#print axioms central
#print axioms mark_power
#print axioms exact_order
#print axioms coeff_one
#print axioms coeff_mul_term
#print axioms append
#print axioms coeff_step
end RecursivePaint
