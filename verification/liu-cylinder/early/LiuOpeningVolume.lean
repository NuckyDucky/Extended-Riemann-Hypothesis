import LiuOpening
import LiuOriginalProbe

/-! Liu (4), pp. 12–15. One edge per pair of cells in the common
partition. Its weight is the coefficient of C − BR/e, with either sign.
This is an equivalence of inequalities, with no positivity assumed for W. -/
noncomputable section
namespace PrimeHorn.InnerPaint.Opening
open FieldTarget.RingPaint.Probes Finset

variable {ι ε : Type}
abbrev Row (ι : Type*) := ι → ℤ

structure Form (ι ε : Type*) where
  edges : Finset ε
  left : ε → ι
  right : ε → ι
  coeff : ε → ℝ

variable (K : Form ι ε)
def low (a b : Row ι) : Row ι := fun i => min (a i) (b i)
def high (a b : Row ι) : Row ι := fun i => max (a i) (b i)

def amount (a : Row ι) :=
  ∑ e ∈ K.edges, K.coeff e * ((a (K.left e) : ℝ) * a (K.right e))
def value (l : List (Row ι)) := (l.map (amount K)).sum

/-- Take the signed k-coordinate before comparing the rows. -/
def crossing (a b : Row ι) (e : ε) : ℝ :=
  let p := gap (a (K.left e), b (K.left e))
  let q := gap (a (K.right e), b (K.right e))
  ((↑(|p*q| - p*q) : ℝ) / 2592)

def charge (a b : Row ι) := crossRead K.edges K.coeff (crossing K a b)

theorem comparator (a b : Row ι) :
    amount K (low a b) + amount K (high a b) - (amount K a + amount K b) = charge K a b := by
  unfold amount charge
  rw [paired,← sum_add_distrib,← sum_add_distrib,← sum_sub_distrib]
  apply sum_congr rfl
  intro e _
  dsimp only [crossing]
  rw [← signed_contact]
  simp only [gain,dot,ordered,low,high,Int.cast_mul,Int.cast_add,Int.cast_sub]
  push_cast
  ring

/-- Positions may be permuted freely between comparisons. Each marked
cost is recorded using our two-layer product, before sorting. -/
inductive Network : List (Row ι) → List (Row ι) → ℝ → Prop
  | done (l) : Network l l 0
  | perm {l r t c} (h : l.Perm r) (next : Network r t c) : Network l t c
  | step (a b : Row ι) {l t c} (next : Network (low a b :: high a b :: l) t c) :
      Network (a :: b :: l) t (charge K a b + c)

theorem exact_change {l t c} (h : Network K l t c) : value K t - value K l = c := by
  induction h with
  | done => ring
  | perm h _ ih =>
    unfold value at *
    rw [(h.map (amount K)).sum_eq]
    exact ih
  | step a b _ ih =>
    simp only [value,List.map_cons,List.sum_cons] at ih ⊢
    linarith [comparator K a b]

def squares (l : List (Row ι)) (x : ι) : ℤ := (l.map fun a => (a x)^2).sum
theorem conserve {l t c} (h : Network K l t c) (x : ι) : squares t x = squares l x := by
  induction h with
  | done => rfl
  | perm h _ ih => exact ih.trans (h.map (fun a : Row ι => (a x)^2)).sum_eq.symm
  | step a b _ ih =>
    rw [ih]
    simp only [squares,List.map_cons,List.sum_cons,← add_assoc]
    exact congrArg (· + _) (sorted (a x,b x)).2.2

def diagonal (s : Finset ι) (d : ι → ℝ) (l : List (Row ι)) :=
  ∑ x ∈ s, d x * (squares l x : ℝ)

/-- F is the retained line and z are all set-aside lines. The diagonal
coefficient includes the half-discriminant. A and B are the input and
set-aside archimedean totals. L is the weighted sum over leaves. -/
theorem volume_iff {l F z c} (h : Network K l (F :: z) c) (s : Finset ι)
    (d : ι → ℝ) (A B L metric : ℝ) :
    let D := L - (A + diagonal s d l - value K l)
    let Wz := B + diagonal s d z - value K z
    amount K F ≤ diagonal s d [F] + D + Wz + A - B + metric ↔ c ≤ L + metric := by
  have hd : diagonal s d l = diagonal s d [F] + diagonal s d z := by
    unfold diagonal
    rw [← sum_add_distrib]
    apply sum_congr rfl
    intro x _
    rw [← conserve K h x]
    simp [squares,mul_add]
  have hc := exact_change K h
  change amount K F + value K z - value K l = c at hc
  dsimp only
  rw [hd]
  constructor <;> intro hx <;> linarith

end PrimeHorn.InnerPaint.Opening
end
open PrimeHorn.InnerPaint.Opening
#print axioms comparator
#print axioms exact_change
#print axioms conserve
#print axioms volume_iff
