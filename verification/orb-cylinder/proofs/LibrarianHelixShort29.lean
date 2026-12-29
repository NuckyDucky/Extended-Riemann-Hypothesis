import LibrarianHelixBinary29
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases

/-! Bound all dimensions by testing just the first five, three, two or one axes. -/
namespace FieldTarget.CylinderThesis.Ellipse.Corners.Census.Faults29
open Finset

def tally : (n : ℕ) → (Fin n → ℕ) → ℕ
  | 0, _ => 0
  | n+1, f => f 0 + tally n (fun i => f i.succ)

theorem tally_eq (n : ℕ) (f : Fin n → ℕ) : tally n f = ∑ i, f i := by
  induction n with
  | zero => simp [tally]
  | succ n ih => rw [tally,Fin.sum_univ_succ,ih]

variable {t k d q m b : ℕ}
def score (T : Fin t → Fin k → Fin 3) (x : Fin k → Fin 3) :=
  tally t fun r => if ∀ i, T r i ≠ x i then 1 else 0

def pad (d : ℕ) (u : Fin k → Fin 3) (i : Fin d) :=
  if h : i.val < k then u ⟨i.val,h⟩ else 1

theorem pad_thin {u : Fin k → Fin 3} (hu : thinPattern u) :
    thinPattern (pad d u) := by
  intro r hr i j hi hj
  unfold pad at hi hj
  split at hi
  · rename_i hi'
    split at hj
    · rename_i hj'
      exact Fin.ext (congrArg (fun z : Fin k => z.val) (hu r hr ⟨i.val,hi'⟩ ⟨j.val,hj'⟩ hi hj))
    · exact (hr hj.symm).elim
  · exact (hr hi.symm).elim

theorem count_tests {p : Fin m → Fin d → ℕ} (h : Visible 6 q p)
    (hd : k ≤ d) (T : Fin t → Fin k → Fin 3) (ht : ∀ r, thinPattern (T r))
    (cost : ∀ x, score T x ≤ b) : t*q ≤ m*b := by
  let X (l : Fin m) (i : Fin k) := missed (p l (i.castLE hd))
  have hits (r : Fin t) :
      q ≤ (univ.filter fun l => ∀ i, T r i ≠ X l i).card := by
    by_contra! hb
    have hc := (h _ hb).coversThin (by decide) (by decide +kernel) (by decide +kernel)
    obtain ⟨l,hl⟩ := hc _ (pad_thin (ht r))
    apply l.property
    refine mem_filter.mpr ⟨mem_univ _,fun i => ?_⟩
    have he : pad d (T r) (i.castLE hd) = T r i := by simp [pad,i.isLt]
    have hh := hl (i.castLE hd)
    rw [he] at hh
    exact hh
  calc
    t*q = ∑ _r : Fin t, q := by simp
    _ ≤ ∑ r : Fin t, ∑ l : Fin m, if ∀ i, T r i ≠ X l i then 1 else 0 := by
      apply sum_le_sum
      intro r _
      simpa only [card_filter] using hits r
    _ = ∑ l : Fin m, score T (X l) := by
      rw [sum_comm]
      simp only [score,tally_eq]
    _ ≤ ∑ _l : Fin m, b := sum_le_sum fun _ _ => cost _
    _ = m*b := by simp

#print axioms tally_eq
#print axioms pad_thin
#print axioms count_tests

def tests5 : Fin 20 → Fin 5 → Fin 3 :=
  ![![0,2,1,1,1],
    ![0,1,2,1,1],
    ![0,1,1,2,1],
    ![0,1,1,1,2],
    ![2,0,1,1,1],
    ![1,0,2,1,1],
    ![1,0,1,2,1],
    ![1,0,1,1,2],
    ![2,1,0,1,1],
    ![1,2,0,1,1],
    ![1,1,0,2,1],
    ![1,1,0,1,2],
    ![2,1,1,0,1],
    ![1,2,1,0,1],
    ![1,1,2,0,1],
    ![1,1,1,0,2],
    ![2,1,1,1,0],
    ![1,2,1,1,0],
    ![1,1,2,1,0],
    ![1,1,1,2,0]]

set_option maxHeartbeats 2400000 in
theorem cost5 (x : Fin 5 → Fin 3) : score tests5 x ≤ 6 := by
  have ht : ∀ a b c d e : Fin 3, score tests5 ![a,b,c,d,e] ≤ 6 := by decide +kernel
  have he : x = ![(x 0),(x 1),(x 2),(x 3),(x 4)] := by
    funext i
    fin_cases i <;> rfl
  rw [he]
  exact ht (x 0) (x 1) (x 2) (x 3) (x 4)

theorem limit4 {d q : ℕ} {p : Fin 12 → Fin d → ℕ} (h : Visible 6 q p)
    (hq : 4 ≤ q) : d < 5 := by
  by_contra! hd
  have ht : ∀ r, thinPattern (tests5 r) := by unfold thinPattern; decide +kernel
  have := count_tests h hd tests5 ht cost5
  omega

#print axioms cost5
#print axioms limit4

def tests3 : Fin 6 → Fin 3 → Fin 3 :=
  ![![0,2,1],
    ![0,1,2],
    ![2,0,1],
    ![1,0,2],
    ![2,1,0],
    ![1,2,0]]

set_option maxHeartbeats 2400000 in
theorem cost3 (x : Fin 3 → Fin 3) : score tests3 x ≤ 2 := by
  have ht : ∀ a b c : Fin 3, score tests3 ![a,b,c] ≤ 2 := by decide +kernel
  have he : x = ![(x 0),(x 1),(x 2)] := by
    funext i
    fin_cases i <;> rfl
  rw [he]
  exact ht (x 0) (x 1) (x 2)

theorem limit5 {d q : ℕ} {p : Fin 12 → Fin d → ℕ} (h : Visible 6 q p)
    (hq : 5 ≤ q) : d < 3 := by
  by_contra! hd
  have ht : ∀ r, thinPattern (tests3 r) := by unfold thinPattern; decide +kernel
  have := count_tests h hd tests3 ht cost3
  omega

#print axioms cost3
#print axioms limit5

def tests2 : Fin 4 → Fin 2 → Fin 3 :=
  ![![0,1],
    ![2,1],
    ![1,0],
    ![1,2]]

set_option maxHeartbeats 2400000 in
theorem cost2 (x : Fin 2 → Fin 3) : score tests2 x ≤ 2 := by
  have ht : ∀ a b : Fin 3, score tests2 ![a,b] ≤ 2 := by decide +kernel
  have he : x = ![(x 0),(x 1)] := by
    funext i
    fin_cases i <;> rfl
  rw [he]
  exact ht (x 0) (x 1)

theorem limit7 {d q : ℕ} {p : Fin 12 → Fin d → ℕ} (h : Visible 6 q p)
    (hq : 7 ≤ q) : d < 2 := by
  by_contra! hd
  have ht : ∀ r, thinPattern (tests2 r) := by unfold thinPattern; decide +kernel
  have := count_tests h hd tests2 ht cost2
  omega

#print axioms cost2
#print axioms limit7

def tests1 : Fin 3 → Fin 1 → Fin 3 :=
  ![![0],
    ![1],
    ![2]]

set_option maxHeartbeats 2400000 in
theorem cost1 (x : Fin 1 → Fin 3) : score tests1 x ≤ 2 := by
  have ht : ∀ a : Fin 3, score tests1 ![a] ≤ 2 := by decide +kernel
  have he : x = ![(x 0)] := by
    funext i
    fin_cases i <;> rfl
  rw [he]
  exact ht (x 0)

theorem limit9 {d q : ℕ} {p : Fin 12 → Fin d → ℕ} (h : Visible 6 q p)
    (hq : 9 ≤ q) : d < 1 := by
  by_contra! hd
  have ht : ∀ r, thinPattern (tests1 r) := by unfold thinPattern; decide +kernel
  have := count_tests h hd tests1 ht cost1
  omega

#print axioms cost1
#print axioms limit9

end FieldTarget.CylinderThesis.Ellipse.Corners.Census.Faults29
