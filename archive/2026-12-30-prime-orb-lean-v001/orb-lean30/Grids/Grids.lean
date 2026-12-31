import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.GroupTheory.GroupAction.Quotient
import Mathlib.GroupTheory.Coset.Card
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.NumberTheory.Real.Irrational
import Mathlib.Tactic.Group
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

noncomputable section
open scoped Classical
namespace OrbContinuous.Grids
variable {G : Type*} [Group G] [Fintype G]

def fixed (H : Subgroup G) (x : G) : ℝ :=
  ∑ q : G ⧸ H, if q = x • q then (1:ℝ) else 0

/-- Every fixed coset contributes exactly |H| conjugators. -/
theorem lift_fixed (H : Subgroup G) (x : G) :
    (Fintype.card H : ℝ) * fixed H x =
      ∑ y : G, if y⁻¹ * (x*y) ∈ H then (1:ℝ) else 0 := by
  let e : G ≃ (G ⧸ H) × H := Subgroup.groupEquivQuotientProdSubgroup
  let f : (G ⧸ H) × H → ℝ := fun p => if p.1 = x • p.1 then 1 else 0
  calc
    _ = ∑ p, f p := by
      rw [Fintype.sum_prod_type]
      rw [fixed, Finset.mul_sum]
      refine Finset.sum_congr rfl ?_
      intro q _
      dsimp only [f]
      by_cases hq : q = x • q
      · simp only [ite_eq_left hq, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      · simp only [ite_eq_right hq, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    _ = _ := by
      rw [← Equiv.sum_comp e f]
      refine Finset.sum_congr rfl ?_
      intro y _
      change (if (y : G ⧸ H) = ((x*y : G) : G ⧸ H) then (1:ℝ) else 0) = _
      simp only [QuotientGroup.eq]

def InvEl (G : Type*) [Group G] := {a : G // a ≠ 1 ∧ a^2 = 1}

instance : Fintype (InvEl G) := by unfold InvEl; infer_instance

def pairH (a : InvEl G) : Subgroup G where
  carrier := {g | g = 1 ∨ g = a.val}
  one_mem' := Or.inl rfl
  mul_mem' := by
    intro x y hx hy
    rcases hx with rfl|rfl <;> rcases hy with rfl|rfl <;>
      simp [← sq, a.property.2]
  inv_mem' := by
    intro x hx
    rcases hx with rfl|rfl
    · simp
    · exact Or.inr (inv_eq_of_mul_eq_one_right (by rw [← sq, a.property.2]))

theorem card_pair (a : InvEl G) : Fintype.card (pairH a) = 2 := by
  let e : Bool → pairH a := fun b => if b then ⟨a.val, Or.inr rfl⟩ else ⟨1, Or.inl rfl⟩
  have h : Function.Bijective e := by
    constructor
    · intro b c h
      have hh := congrArg Subtype.val h
      cases b <;> cases c
      · rfl
      · exact (a.property.1 hh.symm).elim
      · exact (a.property.1 hh).elim
      · rfl
    · rintro ⟨x,hx⟩
      rcases hx with rfl|rfl
      · exact ⟨false,rfl⟩
      · exact ⟨true,rfl⟩
  exact (Fintype.card_congr (Equiv.ofBijective e h)).symm.trans Fintype.card_bool

private theorem contrib (x y : G) :
    (∑ a : InvEl G, if y⁻¹ * (x*y) ∈ pairH a then (1:ℝ) else 0) +
    (1 - (Fintype.card (InvEl G) : ℝ)) * (if y⁻¹ * (x*y) ∈ (⊥ : Subgroup G) then 1 else 0) =
    if x^2 = 1 then 1 else 0 := by
  let z := y⁻¹ * (x*y)
  have hz : z = 1 ↔ x = 1 := by simp [z, inv_mul_eq_one]
  have hz2 : z^2 = 1 ↔ x^2 = 1 := by
    rw [show z^2 = y⁻¹ * (x^2*y) by unfold z; simp only [sq]; group]
    simp [inv_mul_eq_one]
  have mem (a : InvEl G) : y⁻¹ * (x*y) ∈ pairH a ↔ z = 1 ∨ z = a.val := Iff.rfl
  by_cases h : x = 1
  · subst x
    simp [pairH]
  have hn := mt hz.mp h
  simp only [mem, Subgroup.mem_bot, show y⁻¹ * (x*y) ≠ 1 from hn, hn, false_or,
    ite_false, mul_zero, add_zero]
  split
  next h2 =>
    let a : InvEl G := ⟨z,hn,hz2.mpr h2⟩
    rw [Finset.sum_eq_single a]
    · exact ite_eq_left rfl
    · intro b _ hb
      exact ite_eq_right (fun h => hb (Subtype.ext h.symm))
    · simp
  next h2 =>
    apply Finset.sum_eq_zero
    intro a _
    exact ite_eq_right (fun e => h2 (hz2.mp (by rw [e]; exact a.property.2)))

/-- Section 55, in a form cleared of the common denominator d. -/
theorem square_indicator (x : G) :
    2 * (∑ a : InvEl G, fixed (pairH a) x) +
    (1 - (Fintype.card (InvEl G) : ℝ)) * fixed ⊥ x =
    (Fintype.card G : ℝ) * (if x^2 = 1 then 1 else 0) := by
  have hp (a : InvEl G) := lift_fixed (pairH a) x
  simp only [card_pair, Nat.cast_ofNat] at hp
  have hb := lift_fixed (⊥ : Subgroup G) x
  have hcard : Fintype.card (⊥ : Subgroup G) = 1 := Fintype.card_eq_one_iff.mpr
    ⟨1, fun b => Subtype.ext (Subgroup.mem_bot.mp b.property)⟩
  rw [hcard, Nat.cast_one, one_mul] at hb
  rw [Finset.mul_sum]
  simp_rw [hp, hb]
  rw [Finset.sum_comm, Finset.mul_sum, ← Finset.sum_add_distrib]
  simp only [contrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

#print axioms lift_fixed
#print axioms card_pair
#print axioms square_indicator

/-- Upper inclusive prefixes. The two measures can count primes or powers. -/
def piece (E : ℝ → ℝ) (x y : ℝ) (j : ℕ) :=
  E ((x+y)/2^j) - E (x/2^j)

def rightShell (R : ℝ → ℝ) (t : ℝ) := R t - R (t/2)

def total (E Z : ℝ → ℝ) (x y : ℝ) (N : ℕ) :=
  ∑ j ∈ Finset.range N, piece (rightShell (fun t => Z t - 2 * E t)) x y j

theorem telescoping (E Z : ℝ → ℝ) (x y : ℝ) (N : ℕ) :
    total E Z x y N = (piece Z x y 0 - 2 * piece E x y 0) -
      (piece Z x y N - 2 * piece E x y N) := by
  induction N with
  | zero => simp [total]
  | succ n ih =>
    unfold total at *
    rw [Finset.sum_range_succ, ih]
    simp only [piece, rightShell, pow_succ, div_mul_eq_div_div]
    ring

def evenMass (E Z : ℝ → ℝ) (x y : ℝ) (N : ℕ) := piece E x y N + piece Z x y N

/-- Proposition 64.1 including exact width, valid even at depth zero. -/
theorem bracket (E Z : ℝ → ℝ) (hE : Monotone E) (hZ : Monotone Z)
    (x y : ℝ) (hy : 0 ≤ y) (N : ℕ) :
    let C := evenMass E Z x y
    let T := total E Z x y N
    (C 0 - T - C N)/3 ≤ piece E x y 0 ∧
    piece E x y 0 ≤ (C 0 - T + 2*C N)/3 ∧
    (C 0 - T + 2*C N)/3 - (C 0 - T - C N)/3 = C N := by
  have hh : x/2^N ≤ (x+y)/2^N :=
    div_le_div_of_nonneg_right (le_add_of_nonneg_right hy) (by positivity)
  have h1 : 0 ≤ piece E x y N := sub_nonneg.mpr (hE hh)
  have h2 : 0 ≤ piece Z x y N := sub_nonneg.mpr (hZ hh)
  simp only [evenMass, telescoping]
  constructor
  · linarith
  constructor
  · linarith
  · ring

#print axioms telescoping
#print axioms bracket

theorem weighted (E Z y : ℝ) :
    let P := 2*(E+Z)-y
    let D := 2*E-Z
    6*E-y+2*(3*Z-y) = 3*P ∧ min (6*E) (3*Z) = y+P-max D (-2*D) ∧
    min (6*E) (3*Z) ≤ y + P := by
  dsimp
  refine ⟨by ring, ?_, ?_⟩
  · rcases le_total (6*E) (3*Z) with h|h
    · rw [min_eq_left h, max_eq_right (by linarith)]; ring
    · rw [min_eq_right h, max_eq_left (by linarith)]; ring
  · rw [min_le_iff]
    by_contra! hn
    linarith

/-- Summation before choosing the smaller class permits signed weights. -/
theorem signed_family {ι : Type*} (s : Finset ι) (w E Z y : ι → ℝ) (L : ℝ)
    (h : ∑ i ∈ s, w i * (2*(E i + Z i) - y i) ≤ L) :
    min (∑ i ∈ s, w i * (6*E i - y i)) (∑ i ∈ s, w i * (3*Z i - y i)) ≤ L := by
  have he : (∑ i ∈ s, w i * (6*E i - y i)) + 2 * (∑ i ∈ s, w i * (3*Z i - y i)) =
      3 * ∑ i ∈ s, w i * (2*(E i + Z i) - y i) := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib, Finset.mul_sum]
    exact Finset.sum_congr rfl (by intros; ring)
  rw [min_le_iff]
  by_contra! hn
  linarith

/-- Quantitative estimate before taking limits in Corollary 65.2. -/
theorem signed_stop (E Z : ℝ → ℝ) (hE : Monotone E) (hZ : Monotone Z)
    (x y : ℝ) (hy : 0 ≤ y) (N : ℕ) (err : ℕ → ℝ)
    (he : ∀ j < N, -piece (rightShell (fun t => Z t - 2 * E t)) x y j ≤ err j) :
    6 * piece E x y 0 - y ≤ (2 * evenMass E Z x y 0 - y) +
      2 * (∑ j ∈ Finset.range N, err j) + 4 * evenMass E Z x y N := by
  have h : -total E Z x y N ≤ ∑ j ∈ Finset.range N, err j := by
    rw [total, ← Finset.sum_neg_distrib]
    exact Finset.sum_le_sum (fun i hi => he i (Finset.mem_range.mp hi))
  linarith [(bracket E Z hE hZ x y hy N).2.1]

#print axioms weighted
#print axioms signed_family
#print axioms signed_stop

/-- Eq. 260, the arithmetic factor remains visible even at a shared zero. -/
theorem order_nonzero {δ : ℝ} (hi : Irrational δ) (d m n : ℕ) (hd : 0 < d)
    (h : 0 < m + n) : δ / d * m - n ≠ 0 := by
  intro hz
  by_cases hm : m = 0
  · simp [hm] at hz
    omega
  apply hi.ne_rational (↑(n*d)) (↑m)
  push_cast
  have hd' : (d : ℝ) ≠ 0 := by positivity
  have hm' : (m : ℝ) ≠ 0 := by positivity
  field_simp at hz ⊢
  linarith

/-- The hinge identity scaled by n. The boundary cases contribute zero. -/
theorem hinge (x H n z : ℝ) (hp : 0 < H) (hz : 0 ≤ z) (hz' : z ≤ 1) :
    (1-z) * max (x-n) 0 + z * max (x+H-n) 0 - max (x+z*H-n) 0 =
    if x < n ∧ n < x + H then H * (min z ((n-x)/H) - z*((n-x)/H)) else 0 := by
  have a : 0 ≤ z*H := mul_nonneg hz hp.le
  have b : z*H ≤ H := mul_le_of_le_one_left hp.le hz'
  split
  next h =>
    rw [max_eq_right (by linarith : x-n ≤ 0), max_eq_left (by linarith : 0 ≤ x+H-n)]
    rcases le_total z ((n-x)/H) with hh|hh
    · rw [min_eq_left hh]
      have := (le_div_iff₀ hp).mp hh
      rw [max_eq_right (by linarith : x+z*H-n ≤ 0)]
      field_simp
      ring
    · rw [min_eq_right hh]
      have := (div_le_iff₀ hp).mp hh
      rw [max_eq_left (by linarith : 0 ≤ x+z*H-n)]
      field_simp
      ring
  next h =>
    by_cases hx : n ≤ x
    · rw [max_eq_left (by linarith : 0 ≤ x-n), max_eq_left (by linarith : 0 ≤ x+H-n),
        max_eq_left (by linarith : 0 ≤ x+z*H-n)]
      ring
    · have hh : x+H ≤ n := le_of_not_gt (fun hn => h ⟨lt_of_not_ge hx, hn⟩)
      rw [max_eq_right (by linarith : x-n ≤ 0), max_eq_right (by linarith : x+H-n ≤ 0),
        max_eq_right (by linarith : x+z*H-n ≤ 0)]
      ring

#print axioms order_nonzero
#print axioms hinge
end OrbContinuous.Grids

