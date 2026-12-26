import Mathlib

/-!
An instruction is first a fixed integer change of balance. Distinct seam
positions can be prescribed independently. Then we count the labels needed
if the decoder knows the state, or has several ordered slots per cylinder.
-/
namespace GrandRH.Alphabet
open Finset
open scoped Pointwise

/-- The final transition always closes the word. -/
def script (x : ℤ) : List ℤ → List ℤ
  | [] => [-x]
  | y::ys => (y-x)::script y ys

def walk (x : ℤ) : List ℤ → List ℤ
  | [] => []
  | d::ds => (x+d)::walk (x+d) ds

theorem read_script (x : ℤ) (ys : List ℤ) :
    walk x (script x ys) = ys ++ [0] := by
  induction ys generalizing x with
  | nil => simp [script,walk]
  | cons y ys ih => simp [script,walk,ih]

theorem distinct (x : ℤ) : Function.Injective (script x) := by
  intro l r h
  simpa only [read_script,List.append_cancel_right_eq] using congrArg (walk x) h

theorem script_length (x : ℤ) (ys : List ℤ) : (script x ys).length = ys.length + 1 := by
  induction ys generalizing x with
  | nil => rfl
  | cons y ys ih => simp [script,ih]

def letters (A D : Finset ℤ) : Prop := ∀ x ∈ A, ∀ y ∈ A, y-x ∈ D

theorem allowed {A D : Finset ℤ} (h : letters A D) (z : 0 ∈ A)
    (x : ℤ) (hx : x ∈ A) (ys : List ℤ) (hy : ∀ y ∈ ys, y ∈ A) :
    ∀ d ∈ script x ys, d ∈ D := by
  induction ys generalizing x with
  | nil => simpa [script] using h x hx 0 z
  | cons y ys ih =>
    have ht := hy y (by simp)
    simp only [script,List.mem_cons,forall_eq_or_imp]
    exact ⟨h x hx y ht, ih y ht (fun t ht' => hy t (by simp [ht']))⟩

def universal (A D : Finset ℤ) (r : ℕ) :=
  ∀ ys : List ℤ, ys.length = r → (∀ y ∈ ys, y ∈ A ∧ y ≠ 0) →
    ∀ d ∈ script 0 ys, d ∈ D

theorem closes (x : ℤ) (xs : List ℤ) (y : ℤ) :
    -y ∈ script x (xs ++ [y]) := by
  induction xs generalizing x with
  | nil => simp [script]
  | cons z zs ih => simp [script,ih]

/-- Two or more open seams already force every difference, including zero. -/
theorem characterize {A D : Finset ℤ} {r : ℕ} (hr : 2 ≤ r) (z : 0 ∈ A)
    (openState : ∃ y ∈ A, y ≠ 0) : universal A D r ↔ letters A D := by
  refine ⟨?_,fun h ys _ hy => allowed h z 0 z ys (fun y hy' => (hy y hy').1)⟩
  intro hall
  have two (x y : ℤ) (hx : x ∈ A) (hy : y ∈ A) (nx : x ≠ 0) (ny : y ≠ 0) :
      x ∈ D ∧ y-x ∈ D := by
    have t := hall (x::y::List.replicate (r-2) y) (by simp; omega) (by
      intro a ha
      simp only [List.mem_cons, List.mem_replicate] at ha
      rcases ha with rfl|rfl|⟨_,rfl⟩
      · exact ⟨hx,nx⟩
      · exact ⟨hy,ny⟩
      · exact ⟨hy,ny⟩)
    exact ⟨t _ (by simp [script]), t _ (by simp [script])⟩
  intro x hx y hy
  by_cases nx : x = 0
  · subst x
    by_cases ny : y = 0
    · subst y
      obtain ⟨u,hu,nu⟩ := openState
      simpa using (two u u hu hu nu nu).2
    · simpa using (two y y hy hy ny ny).1
  by_cases ny : y = 0
  · subst y
    rw [zero_sub]
    refine hall (List.replicate (r-1) x ++ [x]) (by simp; omega) ?_ _ (closes _ _ _)
    intro a ha
    have : a = x := by
      simp only [List.mem_append, List.mem_replicate, List.mem_singleton] at ha
      exact ha.elim And.right id
    exact this.symm ▸ ⟨hx,nx⟩
  exact (two x y hx hy nx ny).2

theorem lower {A D : Finset ℤ} {m : ℕ} (z : 0 ∈ A)
    (sz : A.card = m+1) (h : letters A D) : 2*m+1 ≤ D.card := by
  have inc : A + (-A) ⊆ D := by
    intro a ha
    obtain ⟨y,hy,t,ht,rfl⟩ := mem_add.mp ha
    have hn : -t ∈ A := by simpa using ht
    simpa using h (-t) hn y hy
  have h₁ := card_le_card inc
  have h₂ := cauchy_davenport_of_isAddTorsionFree (show A.Nonempty from ⟨0,z⟩)
    (show (-A).Nonempty from ⟨0, by simpa using z⟩)
  rw [card_neg,sz] at h₂
  omega

def budget (m n r : ℕ) : Prop :=
  ∃ A D : Finset ℤ, 0 ∈ A ∧ A.card = m+1 ∧ D.card ≤ n ∧ universal A D r

theorem sharp {m n r : ℕ} (hm : 0 < m) (hr : 2 ≤ r) :
    budget m n r ↔ 2*m+1 ≤ n := by
  constructor
  · rintro ⟨A,D,z,sz,c,h⟩
    have op : ∃ y ∈ A, y ≠ 0 := by
      by_contra! hn
      have sub : A ⊆ {0} := fun y hy => mem_singleton.mpr (hn y hy)
      have := card_le_card sub
      simp only [card_singleton] at this
      omega
    exact le_trans (lower z sz ((characterize hr z op).mp h)) c
  · intro hn
    refine ⟨Icc 0 m,Icc (-(m:ℤ)) m,by simp,?_,?_,?_⟩
    · simp [Int.card_Icc]
    · simp only [Int.card_Icc]
      omega
    · intro ys _ hy
      apply allowed _ (by simp) 0 (by simp) ys (fun y h => (hy y h).1)
      intro x hx y hy'
      simp only [mem_Icc] at *
      omega

def starts {m r : ℕ} (f : Fin r → Fin m) : List ℤ :=
  List.ofFn (fun i => ((f i : ℕ) : ℤ)+1)

theorem different_paths {m r : ℕ} :
    Function.Injective (fun f : Fin r → Fin m => script 0 (starts f)) := by
  intro f g h
  have hh := distinct 0 h
  unfold starts at hh
  have he := List.ofFn_injective hh
  funext i
  have := congrFun he i
  apply Fin.ext
  omega

theorem count_paths (m r : ℕ) :
    (univ.image (fun f : Fin r → Fin m => script 0 (starts f))).card = m^r := by
  rw [card_image_of_injective _ different_paths,card_univ]
  simp

/-- One row of a state-dependent decoder. Choose t=m+1 with closure or
t=m without closure, when the terminal flag triggers its own transition. -/
theorem adaptive {n t : ℕ} (ht : 0 < t) :
    (∃ read : Fin n → Fin t, Function.Surjective read) ↔ t ≤ n := by
  constructor
  · rintro ⟨read,h⟩
    simpa using Fintype.card_le_of_surjective read h
  · intro h
    refine ⟨fun a => ⟨a.val % t, Nat.mod_lt _ ht⟩, fun b => ⟨Fin.castLE h b,?_⟩⟩
    exact Fin.ext (Nat.mod_eq_of_lt b.isLt)

theorem slots (N q k : ℕ) :
    Nonempty (Fin N ↪ (Fin k → Fin q)) ↔ N ≤ q^k := by
  constructor
  · rintro ⟨f⟩
    simpa [Fintype.card_fun] using Fintype.card_le_of_injective f f.injective
  · intro h
    exact ⟨(Fin.castLEEmb h).trans finFunctionFinEquiv.symm.toEmbedding⟩

theorem two_slots (m q : ℕ) :
    Nonempty (Fin (2*m+1) ↪ (Fin 2 → Fin q)) ↔ Nat.sqrt (2*m)+1 ≤ q := by
  rw [slots, Nat.succ_le_iff, Nat.succ_le_iff, Nat.sqrt_lt']

theorem nested {m q k r : ℕ} (hm : 0 < m) (hr : 2 ≤ r) :
    budget m (q^k) r ↔ 2*m+1 ≤ q^k := sharp hm hr

#print axioms read_script
#print axioms distinct
#print axioms script_length
#print axioms allowed
#print axioms closes
#print axioms characterize
#print axioms lower
#print axioms sharp
#print axioms different_paths
#print axioms count_paths
#print axioms adaptive
#print axioms slots
#print axioms two_slots
#print axioms nested
end GrandRH.Alphabet
