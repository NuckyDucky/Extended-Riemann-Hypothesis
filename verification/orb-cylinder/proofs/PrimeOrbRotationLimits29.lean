import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-! Lower bounds for a linear combination of rotations and for low-degree
masks on the complete set of Boolean words. -/
noncomputable section
namespace FieldTarget.RotationLimits
open Finset Real
open scoped Classical
set_option maxHeartbeats 960000

variable {A : Type*} [Fintype A]

def mix (a w : A → ℝ) (t : ℝ) : ℝ := ∑ j, w j * sin (a j*t)^2

private theorem annihilate {r : ℕ} (a w : A → ℝ) (h : 2*Fintype.card A < r) :
    ∃ u : Fin (r+1) → ℝ, (∑ i, u i) = 0 ∧ (∃ i, u i ≠ 0) ∧
      ∀ x : ℝ, ∑ i, u i * mix a w (x - (i.val:ℝ)) = 0 := by
  let f : Fin (r+1) → Option (Bool × A) → ℝ := fun i c =>
    match c with
    | none => 1
    | some (true,j) => cos (2 * (a j*i.val))
    | some (false,j) => sin (2 * (a j*i.val))
  have hlin : ¬ LinearIndependent ℝ f := by
    intro hl
    have ht := hl.fintype_card_le_finrank
    simp at ht
    omega
  obtain ⟨u,hu,i,hi⟩ := Fintype.not_linearIndependent_iff.mp hlin
  have hh (k : Option (Bool × A)) : ∑ l, u l * f l k = 0 := by
    simpa only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] using congrFun hu k
  have hsum : ∑ l, u l = 0 := by simpa [f] using hh none
  refine ⟨u,hsum,⟨i,hi⟩,fun x => ?_⟩
  unfold mix
  simp_rw [Finset.mul_sum]
  rw [sum_comm]
  refine sum_eq_zero fun j _ => ?_
  have hc : ∑ l, u l * cos (2*(a j * l.val)) = 0 := hh (some (true,j))
  have hs : ∑ l, u l * sin (2*(a j * l.val)) = 0 := hh (some (false,j))
  calc
    _ = (w j/2) * (∑ l, u l) -
        (w j * cos (2*(a j*x))/2) * (∑ l, u l * cos (2*(a j*l.val))) -
        (w j * sin (2*(a j*x))/2) * (∑ l, u l * sin (2*(a j*l.val))) := by
      rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← sum_sub_distrib,
        ← sum_sub_distrib]
      refine sum_congr rfl fun l _ => ?_
      rw [sin_sq_eq_half_sub, show 2*(a j*(x-l.val)) = 2*(a j*x)-2*(a j*l.val) by ring,
        Real.cos_sub]
      ring
    _ = 0 := by rw [hsum, hc, hs]; ring

theorem lower {r : ℕ} (a w : A → ℝ) {e : ℝ} (_he : 0 ≤ e) (he' : r*e < 1)
    (h : ∀ n : ℕ, 1 ≤ n → n ≤ r → |mix a w n - 1| ≤ e) :
    (r+1)/2 ≤ Fintype.card A := by
  by_contra! hsize
  obtain ⟨u,hu,⟨i,hi⟩,eq⟩ := annihilate (r := r) a w (by omega)
  obtain ⟨p,_,hmax⟩ := exists_max_image (univ : Finset (Fin (r+1))) (fun l => |u l|)
    (univ_nonempty)
  have hp : 0 < |u p| := (abs_pos.mpr hi).trans_le (hmax i (mem_univ _))
  have hdiff (l : Fin (r+1)) (hl : l ≠ p) :
      |mix a w ((p.val:ℝ) - l.val) - 1| ≤ e := by
    have hne : l.val ≠ p.val := fun hh => hl (Fin.ext hh)
    by_cases hle : l.val ≤ p.val
    · simpa only [Nat.cast_sub hle] using h (p.val-l.val) (by omega) (by omega)
    · have hl' : p.val ≤ l.val := by omega
      have hm : mix a w ((p.val:ℝ) - l.val) = mix a w ((l.val:ℝ)-p.val) := by
        refine sum_congr rfl fun j _ => ?_
        rw [← neg_sub (l.val:ℝ) p.val, mul_neg, Real.sin_neg, neg_sq]
      rw [hm]
      simpa only [Nat.cast_sub hl'] using h (l.val-p.val) (by omega) (by omega)
  let E := fun l : Fin (r+1) => u l * (mix a w ((p.val:ℝ) - l.val) - 1)
  have hzero : ∑ l, E l = 0 := by
    simp only [E,mul_sub,mul_one,sum_sub_distrib,eq,hu,sub_zero]
  have single : E p = -u p := by simp [E,mix]
  have erased : (∑ l ∈ univ.erase p, E l) = u p := by
    have := sum_erase_add (univ : Finset (Fin (r+1))) E (mem_univ p)
    rw [hzero,single] at this
    linarith
  have hsmall : |u p| ≤ r * (|u p| * e) := by
    calc
      _ = |∑ l ∈ univ.erase p, E l| := congrArg abs erased.symm
      _ ≤ ∑ _l ∈ univ.erase p, |u p| * e := by
        refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun l hl => ?_)
        unfold E
        rw [abs_mul]
        exact mul_le_mul (hmax l (mem_univ _)) (hdiff l (mem_erase.mp hl).1)
          (abs_nonneg _) hp.le
      _ = _ := by simp [sum_const, nsmul_eq_mul]
  nlinarith [mul_lt_mul_of_pos_right he' hp]


variable {I : Type*} [Fintype I]

/-- Multilinear evaluation on an indicator vector. Replacing any positive
power of a bit by the bit gives this representation on the cube. -/
def evalWords (c : Finset I → ℝ) (x : Finset I) : ℝ :=
  ∑ t ∈ x.powerset, c t

def alternating (f : Finset I → ℝ) :=
  ∑ x ∈ (univ : Finset I).powerset, (-1:ℝ)^x.card * f x

private theorem missing (f : Finset I → ℝ) (i : I) (h : ∀ x, f (insert i x) = f x) :
    alternating f = 0 := by
  unfold alternating
  rw [← insert_erase (mem_univ i), sum_powerset_insert (notMem_erase i univ),
    ← sum_add_distrib]
  refine sum_eq_zero fun x hx => ?_
  have hn : i ∉ x := notMem_mono (mem_powerset.mp hx) (notMem_erase i univ)
  rw [h, card_insert_of_notMem hn, pow_succ]
  ring

omit [Fintype I] in
private theorem powers (x : Finset I) (z : ℝ) :
    (∑ t ∈ x.powerset, z^t.card) = (1+z)^x.card := by
  simpa using (prod_one_add (f := fun _ => z) x).symm

theorem top_zero (c : Finset I → ℝ) (hc : c univ = 0) :
    alternating (evalWords c) = 0 := by
  let U : Finset I := univ
  have he (x : Finset I) : evalWords c x = ∑ t ∈ U.powerset, if t ⊆ x then c t else 0 := by
    rw [← sum_filter]
    have h : U.powerset.filter (fun t => t ⊆ x) = x.powerset := by
      ext t
      simp [U]
    rw [h]
    rfl
  unfold alternating
  simp_rw [he, Finset.mul_sum]
  rw [sum_comm]
  refine sum_eq_zero fun t _ => ?_
  by_cases h : t = univ
  · simp [h,hc]
  have hne : ∃ i, i ∉ t := by
    by_contra! ha
    exact h (by ext; simp [ha])
  obtain ⟨i,hi⟩ := hne
  apply missing (fun x => if t ⊆ x then c t else 0) i
  intro x
  have ht : t ⊆ insert i x ↔ t ⊆ x := by
    constructor
    · intro hs a ha
      exact (mem_insert.mp (hs ha)).resolve_left (fun h => hi (h ▸ ha))
    · exact fun hs => hs.trans (subset_insert _ _)
  simp [ht]

theorem degree_lower [Nonempty I] (c : Finset I → ℝ) (hc : c univ = 0)
    (hz : evalWords c ∅ = 0) {e : ℝ} (he : ∀ x, x ≠ ∅ → |evalWords c x - 1| ≤ e) :
    1 ≤ ((2:ℝ)^Fintype.card I - 1) * e := by
  let S := (univ : Finset I).powerset
  let f := fun x : Finset I => (-1:ℝ)^x.card * (evalWords c x - 1)
  have hm : (∅ : Finset I) ∈ S := by simp [S]
  have ht : ∑ x ∈ S, f x = 0 := by
    simp only [f,mul_sub,mul_one,sum_sub_distrib]
    change alternating (evalWords c) - _ = 0
    unfold S
    rw [top_zero c hc,powers,card_univ]
    simp [zero_pow (Fintype.card_pos (α := I)).ne']
  have hi : (∑ x ∈ S.erase ∅, f x) = 1 := by
    have hh := sum_erase_add S f hm
    have hn : f ∅ = -1 := by simp [f,hz]
    rw [ht,hn] at hh
    linarith
  have hs : ∑ x ∈ S.erase ∅, |f x| ≤ ∑ _x ∈ S.erase ∅, e := by
    refine sum_le_sum fun x hx => ?_
    simpa [f,abs_mul] using he x (mem_erase.mp hx).1
  have hcard : ((S.erase ∅).card:ℝ) = (2:ℝ)^Fintype.card I - 1 := by
    rw [card_erase_of_mem hm, Nat.cast_sub (card_pos.mpr ⟨_,hm⟩)]
    simp [S]
  have h := (abs_sum_le_sum_abs f (S.erase ∅)).trans hs
  rw [hi,abs_one,sum_const,nsmul_eq_mul,hcard] at h
  exact h

theorem degree_sharp [Nonempty I] :
    ∃ c : Finset I → ℝ, c univ = 0 ∧ evalWords c ∅ = 0 ∧
      ∀ x, x ≠ ∅ → |evalWords c x - 1| = 1 / ((2:ℝ)^Fintype.card I - 1) := by
  let n := Fintype.card I
  let e := 1 / ((2:ℝ)^n - 1)
  have h2 : (1:ℝ) < 2^n := one_lt_pow₀ (by norm_num) Fintype.card_pos.ne'
  have hp : 0 < (2:ℝ)^n - 1 := by linarith
  have he : 0 < e := by unfold e; positivity
  let c := fun x : Finset I =>
    (if x = ∅ then (1:ℝ) else 0) + e * (-2)^x.card - (1+e) * (-1)^x.card
  refine ⟨c,?_,?_,?_⟩
  · have hn : (univ : Finset I) ≠ ∅ := univ_nonempty.ne_empty
    unfold c
    rw [ite_eq_right hn,card_univ,zero_add,show (-2:ℝ) = -1 * 2 by norm_num,mul_pow]
    change e * ((-1:ℝ)^n * 2^n) - (1+e) * (-1)^n = 0
    have h : e*2^n = 1+e := by unfold e; field_simp; ring
    linear_combination (-1:ℝ)^n * h
  · simp [evalWords,c]
    <;> ring
  · intro x hx
    have hn : x.card ≠ 0 := card_ne_zero.mpr (nonempty_iff_ne_empty.mpr hx)
    have h : evalWords c x = 1 + e*(-1)^x.card := by
      unfold evalWords c
      rw [sum_sub_distrib,sum_add_distrib,← Finset.mul_sum,← Finset.mul_sum,powers,powers]
      norm_num [hn]
    rw [h,add_sub_cancel_left,abs_mul,abs_of_pos he,abs_pow]
    simp [e,n]

end FieldTarget.RotationLimits
end
#print axioms FieldTarget.RotationLimits.lower
#print axioms FieldTarget.RotationLimits.top_zero
#print axioms FieldTarget.RotationLimits.degree_lower
#print axioms FieldTarget.RotationLimits.degree_sharp
