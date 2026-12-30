import OrbIndependent29
import Mathlib.Tactic.Convert
import Mathlib.Tactic.Ring

noncomputable section
namespace PrimeOrb.Assist.Tight

open Finset FieldTarget FieldTarget.CylinderTest
open OAI.NumberTheory.Transcendence.Tensor.Diagonal.Crossing
open PrimeOrb.PrivateTest PrimeOrb.PrivateResidue PrimeOrb.Rectangle
open scoped Classical
set_option maxHeartbeats 1200000

variable {w : ℕ}

/-- Signed columns use the same sign rule at all four external sites. -/
def sign (j x : Label w) : ℤ := if 0 < j.val ∧ x = j then -1 else 1

def family (w : ℕ) (j : Label w) : Term w :=
  ⟨w - j.val, min j.val w, by omega,
    fun x _ _ => sign j x, fun x _ _ => sign j x,
    fun x _ _ => sign j x, fun x _ _ => sign j x, 0⟩

theorem binary (w : ℕ) (j : Label w) : FieldTarget.AxisTables.Binary (family w j) := by
  refine ⟨?_,?_,?_,?_⟩ <;> intro x i a <;>
    simp only [family, sign] <;> split_ifs <;> norm_num

theorem saturated (w : ℕ) (j : Label w) :
    (family w j).u + (family w j).v = w :=
  Independent.saturated w (2^w) j

theorem coverage (w s : ℕ) (hs : s ≤ 2*w) :
    2^(2*w) ≤ ∑ j, load (family w j) s :=
  Independent.coverage (w := w) (r := 2^w) Nat.lt_two_pow_self s hs

theorem reading (j : Label w) (z : Quad w) :
    read (family w j) z = (2 : ℤ)^(2*w) *
      (sign j z.1.1 * sign j z.1.2 * sign j z.2.1 * sign j z.2.2) := by
  have h : 2*w = (w-j.val) + (w-j.val) + min j.val w + min j.val w := by omega
  rw [h]
  let u := w - j.val
  let v := min j.val w
  let t := sign j z.1.1 * sign j z.1.2 * sign j z.2.1 * sign j z.2.2
  change (∑ _i : Label u, ∑ _j : Label u, ∑ _a : Label v, ∑ _b : Label v, t) =
    (2 : ℤ)^(u+u+v+v) * t
  have count (k : ℕ) (x : ℤ) : (∑ _i : Label k, x) = (2 : ℤ)^k * x := by
    rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
  rw [count u, count u, count v, count v]
  simp only [pow_add, mul_assoc]

theorem sign_ne (j x : Label w) : sign j x ≠ 0 := by
  unfold sign
  split <;> norm_num

theorem dense (j : Label w) (z : Quad w) : read (family w j) z ≠ 0 := by
  rw [reading]
  exact mul_ne_zero (by positivity) (mul_ne_zero
    (mul_ne_zero (mul_ne_zero (sign_ne j z.1.1) (sign_ne j z.1.2)) (sign_ne j z.2.1)) (sign_ne j z.2.2))

/-- Arbitrary nonzero column scales preserve the single-label sign basis. -/
theorem sign_basis (d : Label w → ℚ) (hd : ∀ j, d j ≠ 0) :
    LinearIndependent ℚ (fun j x : Label w => d j * (sign j x : ℚ)) := by
  let a : Label w := ⟨0, by positivity⟩
  have base (i : Label w) : sign i a = 1 := by
    have h : ¬ (0 < i.val ∧ a = i) := by
      rintro ⟨h, rfl⟩
      exact (Nat.lt_irrefl 0) h
    rw [sign, ite_eq_right h]
  apply Fintype.linearIndependent_iff.mpr
  intro c hc
  have eval (p : Label w) : ∑ i, c i * (d i * (sign i p : ℚ)) = 0 := by
    let ev : (Label w → ℚ) →ₗ[ℚ] ℚ := LinearMap.proj p
    have h := congrArg ev hc
    rw [map_sum, map_zero] at h
    simp only [map_smul, smul_eq_mul] at h
    exact h
  have pos (j : Label w) (hj : 0 < j.val) : c j = 0 := by
    have h : ∑ i, (c i * (d i * (sign i a : ℚ)) - c i * (d i * (sign i j : ℚ))) = 0 := by
      rw [sum_sub_distrib, eval, eval, sub_self]
    rw [sum_eq_single_of_mem j (mem_univ _) (by
      intro i _ hi
      rw [base]
      simp [sign, Ne.symm hi])] at h
    rw [base, ← mul_sub] at h
    apply (mul_eq_zero.mp h).resolve_right
    have hjj : sign j j = -1 := by simp [sign, hj]
    rw [hjj]
    push_cast
    convert mul_ne_zero (by norm_num : (2 : ℚ) ≠ 0) (hd j) using 1
    ring
  intro j
  by_cases hj : 0 < j.val
  · exact pos j hj
  have h := eval a
  rw [sum_eq_single_of_mem j (mem_univ _) (by
    intro i _ hi
    have hi' : 0 < i.val := by
      by_contra hn
      exact hi (Fin.ext (by omega))
    rw [pos i hi', zero_mul]), base] at h
  simp [hd j] at h
  exact h

def row (w : ℕ) (j : Label w) (z : Quad w) : ℚ := (read (family w j) z : ℚ)

/-- Every one-coordinate fiber has full column rank, whatever the other
three external labels. Choosing unequal labels on the fixed opposite pair
keeps that entire fiber off the target. -/
theorem four_fibers (a b c : Label w) :
    LinearIndependent ℚ (fun j x => row w j ((x,a),(b,c))) ∧
    LinearIndependent ℚ (fun j x => row w j ((a,x),(b,c))) ∧
    LinearIndependent ℚ (fun j x => row w j ((a,b),(x,c))) ∧
    LinearIndependent ℚ (fun j x => row w j ((a,b),(c,x))) := by
  let d (j : Label w) : ℚ := (2 : ℚ)^(2*w) * sign j a * sign j b * sign j c
  have hd (j : Label w) : d j ≠ 0 := by
    have nz (x : Label w) : (sign j x : ℚ) ≠ 0 := by exact_mod_cast sign_ne j x
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (by positivity) (nz a)) (nz b)) (nz c)
  have hb := sign_basis d hd
  refine ⟨?_,?_,?_,?_⟩ <;>
    convert hb using 1 <;> funext j x <;> simp only [row, reading, d] <;> push_cast <;> ring
private theorem other (hw : 0 < w) (j : Label w) : ∃ l : Label w, l ≠ j := by
  have hp : w < 2^w := Nat.lt_two_pow_self
  by_cases h : j.val = 0
  · exact ⟨⟨1, by omega⟩, fun e => by have := congrArg Fin.val e; simp [h] at this⟩
  · exact ⟨⟨0, by omega⟩, fun e => h (congrArg Fin.val e.symm)⟩

theorem no_private (hw : 0 < w) (j : Label w) :
    privateRows (family w) j = ∅ := by
  obtain ⟨l,hl⟩ := other hw j
  apply eq_empty_of_forall_notMem
  intro z hz
  exact dense l z ((mem_filter.mp hz).2.2.2 l hl)

theorem all_shared (hw : 0 < w) (j : Label w) :
    shared (family w) j = univ.filter (fun z : Quad w => target z = 0) := by
  obtain ⟨l,hl⟩ := other hw j
  ext z
  simp only [shared, mem_filter, mem_univ, true_and]
  exact ⟨fun h => h.1, fun h => ⟨h,dense j z,l,hl,dense l z⟩⟩

theorem modulus_zero (hw : 0 < w) (j : Label w) : modulus (family w) j = 0 := by
  simp [modulus, no_private hw]

theorem weight_one (hw : 0 < w) (j : Label w) : weight (family w) j = 1 := by
  simp [weight, scale, modulus_zero hw]

/-- Already a single column accounts for every ordered off-diagonal pair. -/
theorem full_edges (hw : 0 < w) (j : Label w) :
    bound w + edges (family w) j = (bound w)^2 := by
  have not_allowed (x y : Pair w) :
      ¬ allowed (entries (family w j)) (modulus (family w) j) x y := by
    rw [allowed, modulus_zero hw, Nat.cast_zero, zero_dvd_iff, entries]
    split <;> exact dense j _
  have all (x : Pair w) :
      (univ.filter fun y => y ≠ x ∧
        ¬ allowed (entries (family w j)) (modulus (family w) j) y x) = univ.erase x := by
    ext y
    simp [not_allowed]
  have card : Fintype.card (Pair w) = bound w := card_pair w
  have pos : 0 < bound w := by unfold bound; positivity
  rw [edges, arcs_eq]
  simp only [all, card_erase_of_mem (mem_univ _), card_univ, card, sum_const,
    smul_eq_mul]
  rw [Nat.mul_sub, mul_one, sq, Nat.add_sub_of_le (Nat.le_mul_of_pos_right _ pos)]

theorem no_room (hw : 0 < w) : ¬ Room (family w) := by
  unfold Room
  simp only [weight_one hw, one_mul, not_lt]
  let j : Label w := ⟨0, by positivity⟩
  have hc : (1 : ℝ) ≤ ∑ i, (cost (family w i) : ℝ) := by
    have h : 1 ≤ cost (family w j) := by unfold cost; exact Nat.one_le_pow _ _ (by decide)
    exact le_trans (by exact_mod_cast h : (1 : ℝ) ≤ (cost (family w j) : ℝ))
      (single_le_sum (f := fun i => (cost (family w i) : ℝ))
        (fun _ _ => Nat.cast_nonneg _) (mem_univ j))
  have he : (edges (family w) j : ℝ) ≤ ∑ i, (edges (family w) i : ℝ) :=
    single_le_sum (f := fun i => (edges (family w) i : ℝ))
      (fun _ _ => Nat.cast_nonneg _) (mem_univ j)
  have hb : (bound w : ℝ) + edges (family w) j = (bound w : ℝ)^2 := by
    exact_mod_cast full_edges hw j
  rw [← hb]
  exact le_trans (add_le_add le_rfl he) (le_mul_of_one_le_left (by positivity) hc)



/-- A nonzero integer mark annihilating even one everywhere-nonzero
column needs at least two units of total absolute mass. -/
theorem mass_lower {I : Type} [Fintype I] (f g : I → ℤ)
    (nz : ∃ x, f x ≠ 0) (denseG : ∀ x, g x ≠ 0) (kill : ∑ x, f x * g x = 0) :
    2 ≤ ∑ x, |f x| := by
  classical
  obtain ⟨x,hx⟩ := nz
  have more : ∃ y, y ≠ x ∧ f y ≠ 0 := by
    by_contra! no
    rw [sum_eq_single_of_mem x (mem_univ _) (by
      intro y _ hy
      rw [no y hy, zero_mul])] at kill
    exact mul_ne_zero hx (denseG x) kill
  obtain ⟨y,hy,hfy⟩ := more
  have hxpos := abs_pos.mpr hx
  have hypos := abs_pos.mpr hfy
  calc
    2 ≤ ∑ z ∈ ({x,y} : Finset I), |f z| := by
      rw [sum_insert (by simp [Ne.symm hy] : x ∉ ({y} : Finset I)), sum_singleton]
      omega
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun i _ _ => abs_nonneg _)

def Witness (w : ℕ) (f : Quad w → ℤ) : Prop :=
  (∀ j, ∑ z, f z * read (family w j) z = 0) ∧ ∑ z, f z * target z ≠ 0

theorem unit_pair (hw : 0 < w) :
    ∃ f : Quad w → ℤ, Witness w f ∧ (∀ z, |f z| ≤ 1) ∧ (∑ z, |f z|) = 2 := by
  let a : Label w := ⟨0, by positivity⟩
  let b : Label w := ⟨1, one_lt_pow₀ (by decide : 1 < (2 : ℕ)) hw.ne'⟩
  have hab : a ≠ b := fun h => (by decide : (0 : ℕ) ≠ 1) (congrArg Fin.val h)
  let p : Quad w := ((a,a),(a,a))
  let q : Quad w := ((a,a),(b,b))
  have hpq : p ≠ q := by simp [p,q,hab]
  let f (z : Quad w) : ℤ := (if p = z then 1 else 0) - (if q = z then 1 else 0)
  have eval (g : Quad w → ℤ) : ∑ z, f z * g z = g p - g q := by
    simp [f, sub_mul, ite_mul, sum_sub_distrib]
  refine ⟨f, ⟨fun j => ?_, ?_⟩, ?_, ?_⟩
  · rw [eval, reading, reading]
    simp only [p,q,sign]
    split_ifs <;> ring
  · rw [eval]
    simp [p,q,target,hab]
  · intro z
    unfold f
    split_ifs <;> norm_num
  · have eq (z : Quad w) :
        |f z| = (if p = z then (1 : ℤ) else 0) + (if q = z then 1 else 0) := by
      unfold f
      by_cases he : p = z
      · have hq : q ≠ z := fun h => hpq (he.trans h.symm)
        simp [he, hq]
      · by_cases hq : q = z <;> simp [he, hq]
    simp [eq, sum_add_distrib]

theorem separates (hw : 0 < w) : Separates 0 (family w) := by
  obtain ⟨f, hf, h, _⟩ := unit_pair hw
  exact ⟨f, by simpa using h, hf.1, hf.2⟩

theorem witness_nonzero {f : Quad w → ℤ} (hf : Witness w f) : ∃ z, f z ≠ 0 := by
  by_contra! h
  exact hf.2 (by simp [h])

theorem least_mass (hw : 0 < w) :
    IsLeast {m : ℤ | ∃ f, Witness w f ∧ (∑ z, |f z|) = m} 2 := by
  obtain ⟨f, hf, _, h⟩ := unit_pair hw
  refine ⟨⟨f,hf,h⟩, ?_⟩
  rintro m ⟨g,hg,rfl⟩
  let j : Label w := ⟨0, by positivity⟩
  exact mass_lower g _ (witness_nonzero hg) (dense j) (hg.1 j)

theorem least_height (hw : 0 < w) :
    IsLeast {m : ℤ | ∃ f, Witness w f ∧ ∀ z, |f z| ≤ m} 1 := by
  obtain ⟨f, hf, h, _⟩ := unit_pair hw
  refine ⟨⟨f,hf,h⟩, ?_⟩
  rintro m ⟨g,hg,b⟩
  obtain ⟨z,hz⟩ := witness_nonzero hg
  have hpos := abs_pos.mpr hz
  exact le_trans (by omega : 1 ≤ |g z|) (b z)

#print axioms binary
#print axioms saturated
#print axioms coverage
#print axioms four_fibers
#print axioms all_shared
#print axioms no_room
#print axioms mass_lower
#print axioms separates
#print axioms least_mass
#print axioms least_height
end PrimeOrb.Assist.Tight


