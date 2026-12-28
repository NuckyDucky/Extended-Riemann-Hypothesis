import OrbCyclic
import Mathlib.Data.Fintype.Sets

/- From orb-research/algebra/SignCount.lean, lines 386–545.
The common code from OrbDelay through its kernel theorem is already
present in OrbCyclic, verbatim, from the same project. -/
namespace OrbDelay.SignCount
set_option maxHeartbeats 8000000
set_option maxRecDepth 10000

abbrev Ix (d : ℕ) := List.Vector (Fin 3) d
abbrev Bits := Bool × Bool × Bool
def sign (b : Bool) : F := if b then 1 else -1
def triple (x : Bits) : V := (sign x.1, sign x.2.1, sign x.2.2)
def canon (z : Bool) (b : Bits) : Bits :=
  if z then (if b.1 && !b.2.1 then (false,true,b.2.2) else b)
  else if b=(true,true,true) then (false,false,false) else b

theorem local_eq : ∀ z x y, terminal z (triple x-triple y) ↔ canon z x = canon z y := by
  decide +kernel
theorem idem : ∀ z x, canon z (canon z x) = canon z x := by decide +kernel

def Solo (z : Bool) (x : Bits) := ∀ y, canon z x = canon z y → x = y
instance (z : Bool) (x : Bits) : Decidable (Solo z x) := by unfold Solo; infer_instance
abbrev Reps (z : Bool) := {x : Bits // canon z x = x}
abbrev Singles (z : Bool) := {x : Bits // Solo z x}
abbrev Pair (z : Bool) (x : Bits) := {y : Bits // canon z x = canon z y}
def bad (z : Bool) : Bits := if z then (true,false,false) else (true,true,true)
theorem numReps : ∀ z, Fintype.card (Reps z) = if z then 6 else 7 := by decide +kernel
theorem numSolo : ∀ z, Fintype.card (Singles z) = if z then 4 else 6 := by decide +kernel
theorem numPair : ∀ z x, Fintype.card (Pair z x) ≤ 2 := by decide +kernel
theorem numBad : ∀ z, Fintype.card (Pair z (bad z)) = 2 := by decide +kernel

variable {d : ℕ}
def node (z : Bool) (s : Ix d) := z && s.val.all (· == 0)
def lift (x : Ix d → Bits) : Input := fun s =>
  if h : s.length=d then triple (x ⟨s,h⟩) else 0
def obs (z : Bool) (x : Ix d → Bits) : Fin (3^(d+1)) → F := fun i => signal d z (lift x) i.val

theorem obsEq (z : Bool) (x y : Ix d → Bits) :
    obs z x = obs z y ↔ ∀ i, canon (node z i) (x i) = canon (node z i) (y i) := by
  constructor
  · intro h i
    obtain ⟨s, hs⟩ := i
    have H := (kernel d z (lift x) (lift y)).mp (fun j hj => congrFun h ⟨j,hj⟩) s hs
    simpa [node, lift, hs, local_eq] using H
  intro h
  funext i
  apply (kernel d z (lift x) (lift y)).mpr _ i.val i.isLt
  intro s hs
  simpa [node, lift, hs, local_eq] using h ⟨s,hs⟩

open scoped Classical
def choices (P : Ix d → Bits → Prop) (Q : (Ix d → Bits) → Prop)
    (h : ∀ x, Q x ↔ ∀ i, P i (x i)) :
    {x // Q x} ≃ ((i : Ix d) → {b // P i b}) where
  toFun x i := ⟨x.val i, (h x.val).mp x.property i⟩
  invFun y := ⟨fun i => (y i).val, (h _).mpr (fun i => (y i).property)⟩
  left_inv _ := rfl
  right_inv _ := rfl

noncomputable def classes (d : ℕ) (z : Bool) :
    ((i : Ix d) → Reps (node z i)) ≃ Set.range (obs (d:=d) z) := by
  refine Equiv.ofBijective
    (fun r => ⟨obs z (fun i => (r i).val), ⟨_,rfl⟩⟩) ⟨?_,?_⟩
  · intro a b hab
    have H := (obsEq z (fun i => (a i).val) (fun i => (b i).val)).mp (congrArg Subtype.val hab)
    funext i
    exact Subtype.ext ((a i).property.symm.trans ((H i).trans (b i).property))
  rintro ⟨_,x,rfl⟩
  refine ⟨fun i => ⟨canon (node z i) (x i), idem _ _⟩, Subtype.ext ?_⟩
  exact (obsEq z _ x).mpr (fun i => idem _ _)

def UniqueInput (z : Bool) (x : Ix d → Bits) := ∀ y, obs z x = obs z y → x = y
theorem unique_iff (z : Bool) (x : Ix d → Bits) :
    UniqueInput z x ↔ ∀ i, Solo (node z i) (x i) := by
  constructor
  · intro h i b hb
    have E := h (Function.update x i b) (by
      apply (obsEq z _ _).mpr
      intro j
      by_cases H : j=i
      · subst j; simpa using hb
      simp [H])
    simpa using congrFun E i
  intro h y e
  exact funext (fun i => h i _ ((obsEq z x y).mp e i))

def zeroPath (d : ℕ) : Ix d := ⟨List.replicate d 0, by simp⟩
theorem onlyzero (s : Ix d) : node true s = true ↔ s = zeroPath d := by
  have E : s = zeroPath d ↔ s.val = List.replicate d 0 := by
    constructor
    · rintro rfl; rfl
    obtain ⟨l,hl⟩ := s
    change l = _ → _
    rintro rfl
    rfl
  rw [E]
  simp [node, List.all_eq_true, List.eq_replicate_iff, s.property]

theorem product (d a b : ℕ) :
    (∏ i : Ix d, if node true i then a else b) = a * b^(3^d - 1) := by
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ (zeroPath d))]
  have E : (∏ i ∈ Finset.univ.erase (zeroPath d), if node true i then a else b) =
      ∏ _i ∈ Finset.univ.erase (zeroPath d), b := by
    apply Finset.prod_congr rfl
    intro i hi
    exact ite_eq_right (mt (onlyzero i).mp (Finset.mem_erase.mp hi).1)
  rw [E, ite_eq_left ((onlyzero _).mpr rfl), Finset.prod_const,
    Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ]
  simp [Ix]

theorem classCount (d : ℕ) :
    Fintype.card (Set.range (obs (d:=d) true)) = 6 * 7^(3^d-1) := by
  rw [← Fintype.card_congr (classes d true), Fintype.card_pi]
  simp only [numReps]
  exact product d 6 7

theorem uniqueCount (d : ℕ) :
    Fintype.card {x : Ix d → Bits // UniqueInput true x} = 4 * 6^(3^d-1) := by
  rw [Fintype.card_congr (choices (fun i => Solo (node true i)) _ (unique_iff true)),
      Fintype.card_pi]
  simp only [numSolo]
  exact product d 4 6

abbrev Fiber (z : Bool) (x : Ix d → Bits) := {y // obs z x = obs z y}
theorem fiberCount (z : Bool) (x : Ix d → Bits) :
    Fintype.card (Fiber z x) = ∏ i, Fintype.card (Pair (node z i) (x i)) := by
  let e : Fiber z x ≃ ((i : Ix d) → Pair (node z i) (x i)) :=
    choices (fun i y => canon (node z i) (x i) = canon (node z i) y) _ (obsEq z x)
  rw [Fintype.card_congr e, Fintype.card_pi]

theorem maxFiber (z : Bool) (x : Ix d → Bits) :
    Fintype.card (Fiber z x) ≤ 2^(3^d) := by
  rw [fiberCount]
  calc
    _ ≤ ∏ _i : Ix d, (2 : ℕ) := Finset.prod_le_prod fun _ _ => numPair _ _
    _ = _ := by simp [Ix]

theorem attained (d : ℕ) (z : Bool) :
    Fintype.card (Fiber z (fun i : Ix d => bad (node z i))) = 2^(3^d) := by
  rw [fiberCount]
  simp [numBad, Ix]

theorem inputCount (d : ℕ) : Fintype.card (Ix d → Bits) = 8^(3^d) := by
  rw [Fintype.card_fun]
  simp [Bits, Ix]

theorem positiveCounts (d : ℕ) :
    Fintype.card (Set.range (obs (d:=d) false)) = 7^(3^d) ∧
    Fintype.card {x : Ix d → Bits // UniqueInput false x} = 6^(3^d) := by
  rw [← Fintype.card_congr (classes d false), Fintype.card_pi,
      Fintype.card_congr (choices (fun i => Solo (node false i)) _ (unique_iff false)),
      Fintype.card_pi]
  simp [numReps, numSolo, node, Ix]

#print axioms obsEq
#print axioms classCount
#print axioms uniqueCount
#print axioms fiberCount
#print axioms maxFiber
#print axioms attained
#print axioms inputCount
#print axioms positiveCounts

end OrbDelay.SignCount
