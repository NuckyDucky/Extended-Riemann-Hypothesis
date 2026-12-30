import OrbLoops29
import OrbGeneralFactors29

noncomputable section
namespace PrimeOrb.Local29
open OAI.NumberTheory.Transcendence.Tensor.Diagonal.Patch
open OAI.NumberTheory.Transcendence.Tensor.Diagonal.Crossing
open PrimeOrb.Loops29
set_option maxHeartbeats 1800000

variable {w C : ℕ} (P : Polygon 4 w 4)

/-- One terminal and its three incident labels. Sorted nonloops contribute
    at the source in the first family and at the target in the second. -/
abbrev Site (i : Fin 4) :=
  Label w × (∀ e : Nonloop 4, e.val.src = i.val → Label (P.web.d e.val)) ×
    (∀ e : Nonloop 4, e.val.tgt = i.val → Label (P.web.d e.val))

abbrev Row := ∀ i : Fin 4, Site P i

def readSite (x : Fin 4 → Label w) (r t : Ports P) : Row P :=
  fun i => (x i, fun e _ => r e, fun e _ => t e)

def sources (z : Row P) : Ports P := fun e => (z e.val.code.1).2.1 e rfl
def targets (z : Row P) : Ports P := fun e => (z e.val.code.2).2.2 e rfl

def splice (S : Slice) (x y : Row P) : Row P :=
  fun i => if S i.val then x i else y i

variable (enc : Fin 4 → Label w → Msg w)

def input (z : Row P) : Bdy w 4 := fun i => enc i (z i).1

def value (z : Row P) := W P (input P enc z) (sources P z) (targets P z)

theorem value_splice (S : Slice) (x y : Row P) :
    value P enc (splice P S x y) =
      W P ((terminal w 4).mix S (input P enc x) (input P enc y))
        (mixSrc P S (sources P x) (sources P y))
        (mixTgt P S (targets P x) (targets P y)) := by
  unfold value
  congr 1
  · funext i
    change enc i ((if S i.val then x i else y i)).1 =
      if S i.val then enc i (x i).1 else enc i (y i).1
    split <;> rfl
  · funext e
    let i := e.val.code.1
    let read : Site P i → Label (P.web.d e.val) := fun z => z.2.1 e rfl
    change read (if S e.val.src then x i else y i) =
      if S e.val.src then read (x i) else read (y i)
    exact apply_ite read _ _ _
  · funext e
    let i := e.val.code.2
    let read : Site P i → Label (P.web.d e.val) := fun z => z.2.2 e rfl
    change read (if S e.val.tgt then x i else y i) =
      if S e.val.tgt then read (x i) else read (y i)
    exact apply_ite read _ _ _

theorem rectangle (S : Slice) (x y : Row P) :
    value P enc x * value P enc y =
    value P enc (splice P S x y) * value P enc (splice P S y x) := by
  rw [value_splice, value_splice]
  exact (Loops29.rectangle P S (input P enc x) (input P enc y)
    (sources P x) (targets P x) (sources P y) (targets P y)).symm

def pack (a : Site P 0) (b : Site P 1) (c : Site P 2) (d : Site P 3) : Row P :=
  Fin.cases (motive := Site P) a
    (Fin.cases (motive := fun i : Fin 3 => Site P i.succ) b
      (Fin.cases (motive := fun i : Fin 2 => Site P i.succ.succ) c
        (Fin.cases (motive := fun i : Fin 1 => Site P i.succ.succ.succ) d (fun i => i.elim0))))

theorem pack_eta (z : Row P) : pack P (z 0) (z 1) (z 2) (z 3) = z := by
  funext i
  have hi : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by omega
  rcases hi with rfl | rfl | rfl | rfl <;> rfl

theorem factors (hp : P.Small C) :
    ∃ (f : Site P 0 → ℤ) (g : Site P 1 → ℤ) (h : Site P 2 → ℤ) (k : Site P 3 → ℤ),
      (∀ (x : Fin 4 → Label w) (r t : Ports P),
        W P (fun i => enc i (x i)) r t =
          f (readSite P x r t 0) * g (readSite P x r t 1) *
          h (readSite P x r t 2) * k (readSite P x r t 3)) ∧
      (∀ a, |f a| ≤ 2^(2*C*w)) ∧ (∀ b, |g b| ≤ 2^(2*C*w)) ∧
      (∀ c, |h c| ≤ 2^(2*C*w)) ∧ (∀ d, |k d| ≤ 2^(2*C*w)) := by
  let T := fun a b c d => value P enc (pack P a b c d)
  have hb : ∀ a b c d, |T a b c d| ≤ 2^(2*C*w) :=
    fun _ _ _ _ => Loops29.bound P hp _ _ _
  have expand (x y : Row P) : value P enc x * value P enc y =
      T (x 0) (x 1) (x 2) (x 3) * T (y 0) (y 1) (y 2) (y 3) := by
    unfold T
    rw [pack_eta, pack_eta]
  have swap (S : Slice) (a i : Site P 0) (b j : Site P 1)
      (c l : Site P 2) (d m : Site P 3) :=
    (rectangle P enc S (pack P a b c d) (pack P i j l m)).trans
      (expand (splice P S (pack P a b c d) (pack P i j l m))
        (splice P S (pack P i j l m) (pack P a b c d)))
  have ex := GeneralFactors29.four_sites T
    (pow_nonneg (by decide : (0 : ℤ) ≤ 2) (2*C*w)) hb
    (fun a b c d i j l m => swap (fun n => decide (n ≠ 0)) a i b j c l d m)
    (fun a b c d i j l m => swap (fun n => decide (n ≠ 1)) a i b j c l d m)
    (fun a b c d i j l m => swap (fun n => decide (n ≠ 2)) a i b j c l d m)
  obtain ⟨f,g,h,k,he,hs⟩ := ex
  refine ⟨f,g,h,k,?_,hs⟩
  intro x r t
  let z := readSite P x r t
  have e := he (z 0) (z 1) (z 2) (z 3)
  unfold T at e
  rw [pack_eta] at e
  exact e

#print axioms value_splice
#print axioms rectangle
#print axioms pack_eta
#print axioms factors
end PrimeOrb.Local29
end
