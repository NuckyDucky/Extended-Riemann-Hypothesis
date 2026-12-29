import PrimeOrbMinor29
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-! # From a height obstruction to an exact rational expansion -/
noncomputable section
namespace PrimeOrb.Triangle.Minor
open Finset FieldTarget FieldTarget.CylinderTest FieldTarget.AxisTables
open OAI.NumberTheory.Transcendence.Tensor.Diagonal.Crossing
open scoped Classical
set_option maxHeartbeats 1500000
variable {w r : ℕ}

/-- Select actual observations, without any basis change on the readings. -/
theorem sample {I X : Type} [Fintype I] [DecidableEq I] [Fintype X]
    (F : I → X → ℤ) (h : LinearIndependent ℚ (fun i x => (F i x : ℚ))) :
    ∃ z : I → X, Function.Injective z ∧ (Matrix.of fun i k => F i (z k)).det ≠ 0 := by
  let M : Matrix I X ℚ := Matrix.of fun i x => (F i x : ℚ)
  have hm : LinearIndependent ℚ M.row := h
  obtain ⟨J,a,inj,span,li⟩ := exists_linearIndependent' ℚ M.col
  let := Fintype.ofInjective a inj
  have card : Fintype.card I = Fintype.card J := by
    rw [← finrank_span_eq_card li,span,Matrix.finrank_span_range_col]
    exact hm.rank_matrix.symm
  let e := Fintype.equivOfCardEq card
  let z : I → X := a ∘ e
  let A : Matrix I I ℤ := Matrix.of fun i k => F i (z k)
  let B := (Int.castRingHom ℚ).mapMatrix A
  have hb : LinearIndependent ℚ B.col := li.comp e e.injective
  have unit : IsUnit B := Matrix.vecMul_surjective_iff_isUnit.mp hb.vecMul_surjective
  have nz := ((Matrix.isUnit_iff_isUnit_det B).mp unit).ne_zero
  refine ⟨z,inj.comp e.injective,?_⟩
  intro vanish
  change A.det = 0 at vanish
  apply nz
  unfold B
  rw [← RingHom.map_det,vanish,map_zero]

def augmented (t : Fin r → Term w) : Option (Fin r) → Quad w → ℤ
  | none => target
  | some j => read (t j)

def Exact (t : Fin r → Term w) : Prop :=
  (fun x : Quad w => (target x : ℚ)) ∈ Submodule.span ℚ (Set.range (col t))

def Affordable (t : Fin r → Term w) : Prop :=
  ∀ z : Option (Fin r) → Quad w, Function.Injective z →
    Room w 33 (Matrix.of fun i k => augmented t i (z k))

theorem independent (hw : 3 ≤ w) (t : Fin (w+2) → Term w) (ht : ∀ i, Binary (t i))
    (bad : ¬ Separates 33 t) : LinearIndependent ℚ (col t) := by
  rw [Fintype.linearIndependent_iff]
  intro a h i
  obtain ⟨f,hf,_,hn⟩ := erase (r := w+1) t i
    (one_more hw _ (fun k => ht (i.succAbove k))) le_rfl bad
  have eq : (∑ j, a j * (pairing f (read (t j)) : ℚ)) = 0 := by
    calc
      _ = ∑ x, (f x : ℚ) * (∑ j, a j • col t j) x := by
        simp only [pairing,Int.cast_sum,Int.cast_mul,Finset.sum_apply,Pi.smul_apply,
          smul_eq_mul,col,mul_sum]
        rw [sum_comm]
        exact sum_congr rfl (fun _ _ => sum_congr rfl (fun _ _ => by ring))
      _ = 0 := by rw [h]; simp
  rw [sum_eq_single_of_mem i (mem_univ _) (fun j _ hj => by rw [hf.2 j hj]; simp)] at eq
  exact (mul_eq_zero.mp eq).resolve_right (by exact_mod_cast hn)

theorem exact_excludes (t : Fin r → Term w) (h : Exact t) (C : ℕ) :
    ¬ Separates C t := by
  rintro ⟨f,_,kill,ne⟩
  have ortho (y : Quad w → ℚ) (hy : y ∈ Submodule.span ℚ (Set.range (col t))) :
      ∑ x, (f x : ℚ)*y x = 0 := by
    induction hy using Submodule.span_induction with
    | mem a ha =>
      obtain ⟨j,rfl⟩ := ha
      unfold col
      exact_mod_cast kill j
    | zero => simp
    | add a b _ _ ih jh => simp [mul_add,sum_add_distrib,ih,jh]
    | smul z a _ ih =>
      simp only [Pi.smul_apply,smul_eq_mul]
      simp_rw [mul_left_comm (↑(f _)) z]
      rw [← mul_sum,ih,mul_zero]
  apply ne
  exact_mod_cast ortho _ h

/-- If exact expansion fails and the columns are independent, both masks
can use one common set of at most r+1 observations. -/
theorem dual (t : Fin r → Term w) (li : LinearIndependent ℚ (col t))
    (no : ¬ Exact t) (budget : Affordable t) :
    Separates 33 t ∧ ∀ j, Area t j := by
  have h : LinearIndependent ℚ (fun i x => (augmented t i x : ℚ)) :=
    linearIndependent_option.mpr ⟨li,no⟩
  obtain ⟨z,hz,det⟩ := sample _ h
  let A := Matrix.of fun i k => augmented t i (z k)
  change A.det ≠ 0 at det
  have all (i : Option (Fin r)) :
      ∃ f : Quad w → ℤ, (∀ q, |f q| ≤ 2^(33*w)) ∧
      ∀ a, pairing f (augmented t a) =
        A.det * (Pi.single i 1 : Option (Fin r) → ℤ) a := by
    obtain ⟨f,hf,pair⟩ := lift A i z hz (budget z hz)
    refine ⟨f,hf,?_⟩
    intro a
    rw [pair]
    have z' := response A i a 1
    simp only [one_mul] at z'
    exact z'
  obtain ⟨f,hf,hg⟩ := all none
  have kill (i : Fin r) : pairing f (read (t i)) = 0 := by
    simpa only [augmented,Pi.single_eq_of_ne (show some i ≠ none by simp),mul_zero]
      using hg (some i)
  have sees : pairing f target = A.det := by simpa [augmented] using hg none
  refine ⟨⟨f,hf,kill,show pairing f target ≠ 0 from sees ▸ det⟩,?_⟩
  intro j
  obtain ⟨g,hg',hit⟩ := all (some j)
  refine ⟨g,f,⟨hg',?_⟩,⟨hf,fun i _ => kill i⟩,?_⟩
  · intro i ne
    simpa [augmented,ne] using hit (some i)
  · have sees' : pairing g (read (t j)) = A.det := by
      simpa [augmented] using hit (some j)
    rw [sees,sees',kill,zero_mul]
    exact mul_ne_zero det det

theorem exact_of_failure (hw : 3 ≤ w) (t : Fin (w+2) → Term w) (ht : ∀ i, Binary (t i))
    (budget : Affordable t) : ¬ Separates 33 t ↔ Exact t := by
  refine ⟨fun bad => ?_,fun h => exact_excludes t h 33⟩
  by_contra ne
  exact bad (dual t (independent hw t ht bad) ne budget).1

/-- At widths 3 through 12 the complete augmented sample is affordable
using only the legal binary entry bound. -/
theorem budget_twelve (hw : 3 ≤ w) (hw' : w ≤ 12)
    (t : Fin (w+2) → Term w) (ht : ∀ i, Binary (t i)) : Affordable t := by
  intro z _
  apply room_of_bound _ (4+2*w)
  · intro k
    have small (i : Option (Fin (w+2))) : |augmented t i (z k)| ≤ 2^(2*w) := by
      cases i with
      | some j => exact CylinderTest.read_bound _ (ht j) _
      | none =>
        change |target (z k)| ≤ _
        unfold target
        split
        · rw [abs_one]; exact one_le_pow₀ (by decide)
        · rw [abs_zero]; positivity
    apply (sum_le_sum (s := univ) (fun i _ => small i)).trans
    rw [sum_const,card_univ,Fintype.card_option,Fintype.card_fin,nsmul_eq_mul,pow_add]
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    exact_mod_cast (show w+2+1 ≤ 2^4 by omega)
  · rw [Fintype.card_option,Fintype.card_fin,Nat.add_sub_cancel]
    obtain ⟨u,hu⟩ := Nat.exists_eq_add_of_le hw
    rw [hu]
    have e := Nat.mul_le_mul_left u (show u ≤ 9 by omega)
    linarith only [e,show u ≤ 9 by omega]

theorem small_iff (hw : 3 ≤ w) (hw' : w ≤ 12) (t : Fin (w+2) → Term w)
    (ht : ∀ i, Binary (t i)) : ¬ Separates 33 t ↔ Exact t :=
  exact_of_failure hw t ht (budget_twelve hw hw' t ht)

theorem small_mass (t : Fin r → Term w) (d : ℕ)
    (hd : d*r ≤ 33*w)
    (mass : ∀ x, (∑ i, |augmented t i x|) ≤ 2^d) : Affordable t := by
  intro z _
  apply room_of_bound _ d (fun k => mass (z k))
  simpa using hd

theorem mass_iff (hw : 3 ≤ w) (t : Fin (w+2) → Term w) (ht : ∀ i, Binary (t i))
    (mass : ∀ x, (∑ i, |augmented t i x|) ≤ 2^19) : ¬ Separates 33 t ↔ Exact t :=
  exact_of_failure hw t ht (small_mass t 19 (by omega) mass)

end PrimeOrb.Triangle.Minor
end
#print axioms PrimeOrb.Triangle.Minor.sample
#print axioms PrimeOrb.Triangle.Minor.dual
#print axioms PrimeOrb.Triangle.Minor.exact_of_failure
#print axioms PrimeOrb.Triangle.Minor.small_iff
#print axioms PrimeOrb.Triangle.Minor.mass_iff
