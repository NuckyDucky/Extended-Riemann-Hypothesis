import LibrarianHelixBinary29
import Mathlib.Algebra.BigOperators.Fin

/-! A direct certificate for twelve binary visits. Each three hex digits
give the rows selected by one axis, starting at the least significant end. -/
namespace FieldTarget.CylinderThesis.Ellipse.Corners.Census.Faults29
open Finset

def mask (table i : ℕ) : ℕ := table / 4096^i % 4096
def bit (table i l : ℕ) := mask table i / 2^l % 2
def family (table d : ℕ) (i : Fin d) : Finset (Fin 12) :=
  univ.filter fun l => bit table i.val l.val = 1

def directedCount (a b : ℕ) : ℕ :=
  (if a / 2^0 % 2 = 1 ∧ b / 2^0 % 2 ≠ 1 then 1 else 0) +
  (if a / 2^1 % 2 = 1 ∧ b / 2^1 % 2 ≠ 1 then 1 else 0) +
  (if a / 2^2 % 2 = 1 ∧ b / 2^2 % 2 ≠ 1 then 1 else 0) +
  (if a / 2^3 % 2 = 1 ∧ b / 2^3 % 2 ≠ 1 then 1 else 0) +
  (if a / 2^4 % 2 = 1 ∧ b / 2^4 % 2 ≠ 1 then 1 else 0) +
  (if a / 2^5 % 2 = 1 ∧ b / 2^5 % 2 ≠ 1 then 1 else 0) +
  (if a / 2^6 % 2 = 1 ∧ b / 2^6 % 2 ≠ 1 then 1 else 0) +
  (if a / 2^7 % 2 = 1 ∧ b / 2^7 % 2 ≠ 1 then 1 else 0) +
  (if a / 2^8 % 2 = 1 ∧ b / 2^8 % 2 ≠ 1 then 1 else 0) +
  (if a / 2^9 % 2 = 1 ∧ b / 2^9 % 2 ≠ 1 then 1 else 0) +
  (if a / 2^10 % 2 = 1 ∧ b / 2^10 % 2 ≠ 1 then 1 else 0) +
  (if a / 2^11 % 2 = 1 ∧ b / 2^11 % 2 ≠ 1 then 1 else 0) +
  0

theorem count_exact (table : ℕ) {d : ℕ} (i j : Fin d) :
    (family table d i \ family table d j).card =
      directedCount (mask table i.val) (mask table j.val) := by
  have he : family table d i \ family table d j =
      univ.filter (fun l : Fin 12 => bit table i.val l.val = 1 ∧ bit table j.val l.val ≠ 1) := by
    ext l
    simp [family]
  rw [he,card_filter]
  simp only [Fin.sum_univ_succ,Fin.sum_univ_zero,Fin.val_zero,Fin.val_succ,
    bit,directedCount,add_assoc,Nat.reduceAdd]
  repeat' apply congrArg₂ Nat.add
  all_goals first | rfl | (split_ifs <;> first | rfl | contradiction)

def allBelow (f : ℕ → Bool) : ℕ → Bool
  | 0 => true
  | n+1 => f n && allBelow f n

theorem allBelow_spec {f : ℕ → Bool} {n : ℕ} (h : allBelow f n = true)
    (i : ℕ) (hi : i < n) : f i = true := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [allBelow,Bool.and_eq_true] at h
    by_cases he : i = n
    · exact he.symm ▸ h.1
    · exact ih h.2 (by omega)

def verifyPairs (table d q : ℕ) :=
  allBelow (fun i => allBelow (fun j =>
    decide (i = j ∨ q ≤ directedCount (mask table i) (mask table j))) d) d

theorem pairs_ok {table d q : ℕ} (h : verifyPairs table d q = true) :
    Directed q (family table d) := by
  intro i j hij
  rw [count_exact]
  unfold verifyPairs at h
  have ht := allBelow_spec (allBelow_spec h i.val i.isLt) j.val j.isLt
  exact (of_decide_eq_true ht).resolve_left (fun he => hij (Fin.ext he))

def pick (table l i : ℕ) :=
  if bit table (2*i) l = 1 then 2*i else 2*i+1

def verifyDense (table : ℕ) :=
  allBelow (fun l => allBelow (fun i => decide (bit table (pick table l i) l = 1)) 4) 12

theorem dense_ok {table d : ℕ} (hd : 8 ≤ d) (h : verifyDense table = true)
    (l : Fin 12) : 4 ≤ (switched (binaryPlan (family table d) l)).card := by
  let S := switched (binaryPlan (family table d) l)
  have hp (i : Fin 4) : pick table l.val i.val < d := by
    unfold pick
    split <;> omega
  have hm (i : Fin 4) : (⟨pick table l.val i.val,hp i⟩ : Fin d) ∈ S := by
    unfold verifyDense at h
    have hh := of_decide_eq_true (allBelow_spec (allBelow_spec h l.val l.isLt) i.val i.isLt)
    simp [S,switched,binaryPlan,family,hh]
  let g : Fin 4 → ↥S := fun i => ⟨_,hm i⟩
  have inj : Function.Injective g := by
    intro i j he
    have hh : pick table l.val i.val = pick table l.val j.val :=
      congrArg (fun x : ↥S => x.val.val) he
    apply Fin.ext
    unfold pick at hh
    split_ifs at hh <;> omega
  simpa only [Fintype.card_fin,Fintype.card_coe] using Fintype.card_le_of_injective g inj

theorem design {ps : List ℕ} (hi : independent ps) {table q : ℕ}
    (hd : 8 ≤ ps.length) (hp : verifyPairs table ps.length q = true)
    (hr : verifyDense table = true) :
    Distance ps 6 q (binaryPlan (family table ps.length)) :=
  (dense_iff hi (by omega) _ (dense_ok hd hr)).mpr (pairs_ok hp)

def steiner : ℕ := 0xf420bdc87378d452bab86479dc8237b0b4f4ac9536e0d1f28ce7319c363cec413bf8107ea475b8e8a175c4b3b498d672b4c4b3d0e2f1e511aea9356cb154ead9426b9566a9bd042fd132eccd232d8d572ae161e9c99366a5a5a5f180e79596a699a665c5c3a3a9c56381f7e0e231dcb6149eda225daa555ac66399ce131eae251df240db9e461b9276d8ba8457d292d696a695e681978ab75486d792cac353a2e5d1eb014f87378c9b164ed7028fb324cda7458bc353ca8b67498f8707a395c6c3a3c593c6c3
def paley : ℕ := 0xa3a5c5d1c2e397168eb464b9da225ded012f897768c4b3b4e251da8ec713b89476

set_option maxHeartbeats 4000000 in
theorem paley_ok : verifyPairs paley 22 3 = true ∧ verifyDense paley = true := by
  decide +kernel

theorem error_plan {ps : List ℕ} (hi : independent ps) (hd : ps.length = 22) :
    Corrects ps 6 1 0 (binaryPlan (family paley ps.length)) := by
  apply corrects_iff.mpr
  exact design hi (by omega) (by rw [hd]; exact paley_ok.1) paley_ok.2

#print axioms count_exact
#print axioms allBelow_spec
#print axioms pairs_ok
#print axioms dense_ok
#print axioms design
#print axioms paley_ok
#print axioms error_plan
end FieldTarget.CylinderThesis.Ellipse.Corners.Census.Faults29
