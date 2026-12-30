import GreenMeanMark
import GreenBalanceTransfer

/-! The square root belongs at a join. For unequal weights use
the difference of signed totals. Each leaf retains its internal price.
No positivity of the widths is needed once the totals are known. -/
noncomputable section
namespace GreenMeanTree
open PrimeHorn PrimeHorn.AllRanks GreenMeanMark GreenBalanceTransfer GreenWindowTensor

def marked (x : ℝ) := (mark x)^2
def delta (z : DualNumber ℂ) := z.snd.im/2
def mag (z : DualNumber ℂ) := Real.sqrt (-z.fst.re)
def fee (D : ℝ) (z : DualNumber ℂ) := max (mag z - |D|) 0 / 2

theorem root_fee (x y : ℝ) :
    fee (x+y) (marked (x-y)) = GreenJoin.fee x y := by
  rw [fee,mag,marked,magnitude,GreenJoin.fee]
  have H : |x|+|y| = max |x+y| |x-y| := by
    rcases le_total 0 x with hx|hx <;> rcases le_total 0 y with hy|hy
    · rw [abs_of_nonneg hx,abs_of_nonneg hy,abs_of_nonneg (add_nonneg hx hy)]
      exact (max_eq_left (abs_le.mpr ⟨by linarith,by linarith⟩)).symm
    · rw [abs_of_nonneg hx,abs_of_nonpos hy,abs_of_nonneg (by linarith : 0 ≤ x-y),
        max_eq_right (show |x+y| ≤ x-y by rw [abs_le]; constructor <;> linarith)]
      ring
    · rw [abs_of_nonpos hx,abs_of_nonneg hy,abs_of_nonpos (by linarith : x-y ≤ 0),
        max_eq_right (show |x+y| ≤ -(x-y) by rw [abs_le]; constructor <;> linarith)]
      ring
    · rw [abs_of_nonpos hx,abs_of_nonpos hy,abs_of_nonpos (add_nonpos hx hy),
        max_eq_left (show |x-y| ≤ -(x+y) by rw [abs_le]; constructor <;> linarith)]
      ring
  rw [H]
  rcases le_total |x+y| |x-y| with h|h
  · rw [max_eq_right h,max_eq_left (sub_nonneg.mpr h)]
  · rw [max_eq_left h,max_eq_right (sub_nonpos.mpr h),sub_self]

theorem mean_fee (l r x y : ℝ) :
    fee (l*x+r*y) (marked (l*x-r*y)) = GreenJoin.fee (l*x) (r*y) :=
  root_fee _ _

inductive Tree where
  | leaf (net price : ℝ)
  | join (left right : Tree)

def total : Tree → ℝ
  | .leaf d _ => d
  | .join l r => total l + total r

def cost : Tree → ℝ
  | .leaf _ j => j
  | .join l r => cost l + cost r + GreenJoin.fee (total l) (total r)

inductive Record where
  | leaf (price : ℝ)
  | join (z : DualNumber ℂ) (left right : Record)

def store : Tree → Record
  | .leaf _ j => .leaf j
  | .join l r => .join (marked (total l - total r)) (store l) (store r)

/-- Only the current total is passed down. Each node supplies its local mark. -/
def unpack : Record → ℝ → Tree
  | .leaf j, d => .leaf d j
  | .join z l r, d => .join (unpack l ((d+delta z)/2)) (unpack r ((d-delta z)/2))

def read : Record → ℝ → ℝ
  | .leaf j, _ => j
  | .join z l r, d => read l ((d+delta z)/2) + read r ((d-delta z)/2) + fee d z

theorem kids (x y : ℝ) :
    (x+y+delta (marked (x-y)))/2 = x ∧ (x+y-delta (marked (x-y)))/2 = y := by
  rw [delta,marked,signed]
  constructor <;> ring

theorem roundtrip (t : Tree) : unpack (store t) (total t) = t := by
  induction t with
  | leaf => rfl
  | join l r hl hr =>
    rw [store,total,unpack,(kids _ _).1,(kids _ _).2,hl,hr]

theorem bill (t : Tree) : read (store t) (total t) = cost t := by
  induction t with
  | leaf => rfl
  | join l r hl hr =>
    rw [store,total,read,(kids _ _).1,(kids _ _).2,hl,hr,root_fee,cost]

inductive Covers (P : PlaceChoices) : ℝ → ℝ → Tree → Prop where
  | leaf {u v : ℝ} (hu : 0 ≤ u) (hv : u ≤ v) :
      Covers P u v (.leaf (net u v) (area P u v))
  | join {u v w : ℝ} {l r : Tree} (hu : 0 ≤ u) (hv : u ≤ v) (hw : v ≤ w)
      (hl : Covers P u v l) (hr : Covers P v w r) : Covers P u w (.join l r)

theorem actual {P : PlaceChoices} {u v : ℝ} {t : Tree} (h : Covers P u v t) :
    total t = net u v ∧ cost t = area P u v := by
  induction h with
  | leaf => exact ⟨rfl,rfl⟩
  | join hu hv hw _ _ hl hr =>
    rw [total,cost,hl.1,hr.1,hl.2,hr.2,(GreenBalanceTransfer.append hu hv hw).2,area_join P hu hv hw]
    exact ⟨rfl,rfl⟩

theorem price {P : PlaceChoices} {u v : ℝ} {t : Tree} (h : Covers P u v t) :
    read (store t) (net u v) = area P u v := by
  rw [← (actual h).1,bill,(actual h).2]

#print axioms root_fee
#print axioms mean_fee
#print axioms kids
#print axioms roundtrip
#print axioms bill
#print axioms actual
#print axioms price
end GreenMeanTree
