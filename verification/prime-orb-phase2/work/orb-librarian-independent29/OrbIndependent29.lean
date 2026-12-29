import PrimeOrbRectangle29
import PrimeOrbSharedRows29
import Mathlib.LinearAlgebra.LinearIndependent.Defs

noncomputable section
namespace PrimeOrb.Assist.Independent

open Finset FieldTarget FieldTarget.CylinderTest
open OAI.NumberTheory.Transcendence.Tensor.Diagonal.Crossing
open PrimeOrb.PrivateTest PrimeOrb.PrivateResidue
open PrimeOrb.Rectangle
open scoped Classical
set_option maxHeartbeats 1200000

variable {w r : ℕ}

/-- Column zero is constant. Columns 1 through w flip a first-site label.
An additional column flips label one at the second site. -/
def leftSign (w j x : ℕ) : ℤ := if 0 < j ∧ j ≤ w ∧ x = j then -1 else 1
def rightSign (w j y : ℕ) : ℤ := if w < j ∧ y = j - w then -1 else 1

def family (w r : ℕ) (j : Fin r) : Term w :=
  ⟨w - j.val, min j.val w, by omega,
    fun x _ _ => leftSign w j.val x.val,
    fun y _ _ => rightSign w j.val y.val,
    fun _ _ _ => 1, fun _ _ _ => 1, 0⟩

theorem binary (w r : ℕ) (j : Fin r) : FieldTarget.AxisTables.Binary (family w r j) := by
  refine ⟨?_,?_,?_,?_⟩ <;> intro x i a <;>
    simp only [family, leftSign, rightSign] <;> (try split_ifs) <;> norm_num

theorem saturated (w r : ℕ) (j : Fin r) :
    (family w r j).u + (family w r j).v = w := by
  simp only [family]
  omega

theorem reading (j : Fin r) (z : Quad w) :
    read (family w r j) z = (2 : ℤ)^(2*w) *
      (leftSign w j.val z.1.1.val * rightSign w j.val z.1.2.val) := by
  have h : 2*w = (w-j.val) + (w-j.val) + min j.val w + min j.val w := by omega
  rw [h]
  let u := w - j.val
  let v := min j.val w
  let t := leftSign w j.val z.1.1.val * rightSign w j.val z.1.2.val
  change (∑ _i : Label u, ∑ _j : Label u, ∑ _a : Label v, ∑ _b : Label v, t * 1 * 1) =
    (2 : ℤ)^(u+u+v+v) * t
  have count (k : ℕ) (x : ℤ) : (∑ _i : Label k, x) = (2 : ℤ)^k * x := by
    rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
  rw [count u, count u, count v, count v]
  simp only [mul_one, pow_add, mul_assoc]

theorem nonzero_read (j : Fin r) (z : Quad w) : read (family w r j) z ≠ 0 := by
  rw [reading]
  unfold leftSign rightSign
  split_ifs <;> simp

private theorem nearby (j : Fin r) (s d : ℕ) (hj : j.val ≤ w)
    (hl : s ≤ 2*j.val+d) (hr : 2*j.val ≤ s+d) :
    2^(2*w-d) ≤ load (family w r j) s := by
  simp only [load, family, min_eq_left hj]
  apply le_min <;> apply Nat.pow_le_pow_right (by decide : 0 < 2) <;> omega

theorem coverage (hr : w < r) (s : ℕ) (hs : s ≤ 2*w) :
    2^(2*w) ≤ ∑ j, load (family w r j) s := by
  let j : Fin r := ⟨s/2, by omega⟩
  have hj : j.val = s/2 := rfl
  by_cases he : s = 2*j.val
  · exact (nearby (w := w) j s 0 (by omega) (by omega) (by omega)).trans
      (single_le_sum (f := fun i => load (family w r i) s)
        (fun _ _ => Nat.zero_le _) (mem_univ j))
  let k : Fin r := ⟨s/2+1, by omega⟩
  have hk : k.val = s/2+1 := rfl
  have hjk : j ≠ k := fun h => by have := congrArg Fin.val h; omega
  calc
    2^(2*w) = 2^(2*w-1) + 2^(2*w-1) := by
      rw [← Nat.mul_two, ← pow_succ, show 2*w-1+1 = 2*w by omega]
    _ ≤ ∑ i ∈ ({j,k} : Finset (Fin r)), load (family w r i) s := by
      rw [sum_insert (by simp [hjk] : j ∉ ({k} : Finset (Fin r))), sum_singleton]
      exact Nat.add_le_add (nearby (w := w) j s 1 (by omega) (by omega) (by omega))
        (nearby (w := w) k s 1 (by omega) (by omega) (by omega))
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => Nat.zero_le _)

private theorem other (hw : 0 < w) (hr : w < r) (j : Fin r) : ∃ l : Fin r, l ≠ j := by
  by_cases h : j.val = 0
  · exact ⟨⟨1, by omega⟩, fun e => by have := congrArg Fin.val e; simp [h] at this⟩
  · exact ⟨⟨0, by omega⟩, fun e => h (congrArg Fin.val e.symm)⟩

theorem no_private (hw : 0 < w) (hr : w < r) (j : Fin r) :
    privateRows (family w r) j = ∅ := by
  obtain ⟨l,hl⟩ := other hw hr j
  apply eq_empty_of_forall_notMem
  intro z hz
  exact nonzero_read l z ((mem_filter.mp hz).2.2.2 l hl)

theorem all_shared (hw : 0 < w) (hr : w < r) (j : Fin r) :
    shared (family w r) j = univ.filter (fun z : Quad w => target z = 0) := by
  obtain ⟨l,hl⟩ := other hw hr j
  ext z
  simp only [shared, mem_filter, mem_univ, true_and]
  exact ⟨fun h => h.1, fun h => ⟨h,nonzero_read j z,l,hl,nonzero_read l z⟩⟩

theorem modulus_zero (hw : 0 < w) (hr : w < r) (j : Fin r) : modulus (family w r) j = 0 := by
  simp [modulus, no_private hw hr]

theorem weight_one (hw : 0 < w) (hr : w < r) (j : Fin r) : weight (family w r) j = 1 := by
  simp [weight, scale, modulus_zero hw hr]

/-- Already a single column accounts for every ordered off-diagonal pair. -/
theorem full_edges (hw : 0 < w) (hr : w < r) (j : Fin r) :
    bound w + edges (family w r) j = (bound w)^2 := by
  have not_allowed (x y : Pair w) :
      ¬ allowed (entries (family w r j)) (modulus (family w r) j) x y := by
    rw [allowed, modulus_zero hw hr, Nat.cast_zero, zero_dvd_iff, entries]
    split <;> exact nonzero_read j _
  have all (x : Pair w) :
      (univ.filter fun y => y ≠ x ∧
        ¬ allowed (entries (family w r j)) (modulus (family w r) j) y x) = univ.erase x := by
    ext y
    simp [not_allowed]
  have card : Fintype.card (Pair w) = bound w := card_pair w
  have pos : 0 < bound w := by unfold bound; positivity
  rw [edges, arcs_eq]
  simp only [all, card_erase_of_mem (mem_univ _), card_univ, card, sum_const,
    smul_eq_mul]
  rw [Nat.mul_sub, mul_one, sq, Nat.add_sub_of_le (Nat.le_mul_of_pos_right _ pos)]

theorem no_room (hw : 0 < w) (hr : w < r) : ¬ Room (family w r) := by
  unfold Room
  simp only [weight_one hw hr, one_mul, not_lt]
  let j : Fin r := ⟨0, by omega⟩
  have hc : (1 : ℝ) ≤ ∑ i, (cost (family w r i) : ℝ) := by
    have h : 1 ≤ cost (family w r j) := by unfold cost; exact Nat.one_le_pow _ _ (by decide)
    exact le_trans (by exact_mod_cast h : (1 : ℝ) ≤ (cost (family w r j) : ℝ))
      (single_le_sum (f := fun i => (cost (family w r i) : ℝ))
        (fun _ _ => Nat.cast_nonneg _) (mem_univ j))
  have he : (edges (family w r) j : ℝ) ≤ ∑ i, (edges (family w r) i : ℝ) :=
    single_le_sum (f := fun i => (edges (family w r) i : ℝ))
      (fun _ _ => Nat.cast_nonneg _) (mem_univ j)
  have hb : (bound w : ℝ) + edges (family w r) j = (bound w : ℝ)^2 := by
    exact_mod_cast full_edges hw hr j
  rw [← hb]
  exact le_trans (add_le_add le_rfl he) (le_mul_of_one_le_left (by positivity) hc)


theorem separates (r : ℕ) (hw : 0 < w) : Separates 0 (family w r) := by
  let a : Label w := ⟨0, by positivity⟩
  let b : Label w := ⟨1, one_lt_pow₀ (by decide : 1 < (2 : ℕ)) hw.ne'⟩
  have hab : a ≠ b := fun h => (by decide : (0 : ℕ) ≠ 1) (congrArg Fin.val h)
  let p : Quad w := ((a,a),(a,a))
  let q : Quad w := ((a,a),(b,a))
  let f (x : Quad w) : ℤ := (if p = x then 1 else 0) - (if q = x then 1 else 0)
  have eval (g : Quad w → ℤ) : ∑ x, f x * g x = g p - g q := by
    simp [f, sub_mul, ite_mul, sum_sub_distrib]
  refine ⟨f, ?_, fun j => ?_, ?_⟩
  · intro x
    unfold f
    split_ifs <;> norm_num
  · rw [eval, reading, reading]; exact sub_self _
  · rw [eval]
    simp [p, q, target, hab]


abbrev Off (w : ℕ) := {z : Quad w // target z = 0}

def col (w r : ℕ) (j : Fin r) (z : Off w) : ℚ := (read (family w r j) z.val : ℚ)

/-- A row off the target that singles out an index. Row zero is the baseline. -/
private theorem probe (hw : 0 < w) (n : ℕ) (hn : n < w + 2^w) :
    ∃ z : Off w, ∀ j : Fin r, col w r j z =
      if 0 < j.val ∧ n = j.val then -((2 : ℚ)^(2*w)) else (2 : ℚ)^(2*w) := by
  have hpow : w < 2^w := Nat.lt_two_pow_self
  let x : Label w := ⟨if n ≤ w then n else 0, by split <;> omega⟩
  let y : Label w := ⟨n-w, by omega⟩
  let d : Label w := ⟨if x.val = 0 then 1 else 0, by split <;> omega⟩
  have hd : x ≠ d := by
    intro e
    have k := congrArg Fin.val e
    change x.val = (if x.val = 0 then 1 else 0) at k
    split at k <;> omega
  refine ⟨⟨((x,y),(d,y)), by simp [target, hd]⟩, ?_⟩
  intro j
  unfold col
  rw [reading]
  change (( (2 : ℤ)^(2*w) *
    (leftSign w j.val (if n ≤ w then n else 0) * rightSign w j.val (n-w)) : ℤ) : ℚ) = _
  unfold leftSign rightSign
  split_ifs <;> first | omega | simp

theorem independent (hw : 0 < w) (hr : r ≤ w + 2^w) :
    LinearIndependent ℚ (col w r) := by
  obtain ⟨z,hz⟩ := probe (r := r) hw 0 (Nat.add_pos_left hw _)
  apply Fintype.linearIndependent_iff.mpr
  intro c hc
  have eval (p : Off w) : ∑ i, c i * col w r i p = 0 := by
    let ev : (Off w → ℚ) →ₗ[ℚ] ℚ := LinearMap.proj p
    have h := congrArg ev hc
    rw [map_sum, map_zero] at h
    simp only [map_smul, smul_eq_mul] at h
    exact h
  have base (i : Fin r) : col w r i z = (2 : ℚ)^(2*w) := by
    rw [hz, ite_eq_right (by omega : ¬ (0 < i.val ∧ 0 = i.val))]
  have pos (j : Fin r) (hj : 0 < j.val) : c j = 0 := by
    obtain ⟨p,hp⟩ := probe (r := r) hw j.val (by omega)
    have h : ∑ i, (c i * col w r i z - c i * col w r i p) = 0 := by
      rw [sum_sub_distrib, eval, eval, sub_self]
    rw [sum_eq_single_of_mem j (mem_univ _) (by
      intro i _ hi
      have ne : j.val ≠ i.val := fun e => hi (Fin.ext e.symm)
      simp [base, hp, ne])] at h
    rw [base, hp, ite_eq_left ⟨hj,rfl⟩, ← mul_sub] at h
    exact (mul_eq_zero.mp h).resolve_right (by
      have : 0 < (2 : ℚ)^(2*w) := by positivity
      linarith)
  intro j
  by_cases hj : 0 < j.val
  · exact pos j hj
  have h := eval z
  rw [sum_eq_single_of_mem j (mem_univ _) (by
    intro i _ hi
    have hi' : 0 < i.val := by
      by_contra hn
      exact hi (Fin.ext (by omega))
    rw [pos i hi', zero_mul]), base] at h
  exact (mul_eq_zero.mp h).resolve_right (by positivity)

/-- Any list size from w+1 through w+2^w has these properties. -/
theorem diagnostic (hw : 0 < w) (hr : w < r) (hu : r ≤ w + 2^w) :
    (∀ j, FieldTarget.AxisTables.Binary (family w r j)) ∧
    (∀ j, (family w r j).u + (family w r j).v = w) ∧
    (∀ s ≤ 2*w, 2^(2*w) ≤ ∑ j, load (family w r j) s) ∧
    (∀ j, shared (family w r) j = univ.filter (fun z : Quad w => target z = 0)) ∧
    ¬ Room (family w r) ∧ Separates 0 (family w r) ∧ LinearIndependent ℚ (col w r) :=
  ⟨binary w r, saturated w r, coverage hr, all_shared hw hr, no_room hw hr,
    separates r hw, independent hw hu⟩

#print axioms reading
#print axioms coverage
#print axioms all_shared
#print axioms full_edges
#print axioms no_room
#print axioms separates
#print axioms independent
#print axioms diagnostic
end PrimeOrb.Assist.Independent


