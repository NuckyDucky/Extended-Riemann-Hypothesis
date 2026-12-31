import GaoRational31
import SexticBridge31
import Box31

/-! Actual discriminant −23 squarefree norm sequence and rational parity. -/
noncomputable section
namespace ActualGao31

open GaoRational31 SexticBridge31
open FieldTarget.CylinderThesis.Ellipse FieldTarget.CylinderThesis.Ellipse.Product
open scoped Classical

def q : ArithmeticFunction ℝ := ↑(Q kind)
def doubled : ArithmeticFunction ℝ := ↑(Double kind)
def flipped (z : ℕ) : ArithmeticFunction ℝ := ↑(G kind z)

theorem signed_cast : (↑(LocalOrders31.muSigned kind) : ArithmeticFunction ℝ) =
    invCoeff true := inverse_identity true

theorem doubled_at (d : ℕ) : doubled (d^2) = invCoeff true d := by
  rw [doubled,ArithmeticFunction.intCoe_apply,double_square,← signed_cast]
  rfl

theorem doubled_off {m : ℕ} (h : ¬∃ d : ℕ, m = d^2) : doubled m = 0 := by
  have h0 : Double kind m = 0 := by
    by_contra hne
    exact h (double_support kind m hne)
  rw [doubled,ArithmeticFunction.intCoe_apply,h0,Int.cast_zero]

theorem square_identity : q * invCoeff true = doubled := by
  rw [q,doubled,← signed_cast,← ArithmeticFunction.intCoe_mul,GaoRational31.square_identity]

theorem square_factor : q = doubled * coeff true := by
  rw [← square_identity,mul_assoc,EllipseInverse30.signed_inverse.1,mul_one]

theorem square_sum (n : ℕ) : q n = E31.Box.q (invCoeff true) (coeff true) n := by
  rw [square_factor,ArithmeticFunction.mul_apply,
    Nat.sum_divisorsAntidiagonal (fun x y => doubled x * coeff true y),E31.Box.q]
  let s := n.divisors.filter (fun m => ∃ d : ℕ, m = d^2)
  have h : (∑ d ∈ s, doubled d * coeff true (n/d)) =
      ∑ d ∈ n.divisors, doubled d * coeff true (n/d) := by
    apply Finset.sum_subset (Finset.filter_subset _ _)
    intro d hd hn
    have h0 : ¬∃ a : ℕ, d = a^2 := fun he => hn (Finset.mem_filter.mpr ⟨hd,he⟩)
    rw [doubled_off h0,zero_mul]
  rw [← h]
  symm
  refine Finset.sum_bij (fun d _ => d^2) ?_ ?_ ?_ ?_
  · intro d hd
    obtain ⟨h₁,h₂⟩ := Finset.mem_filter.mp hd
    have hn := (Finset.mem_Icc.mp h₁).1.trans (Finset.mem_Icc.mp h₁).2
    exact Finset.mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨h₂,by omega⟩,d,rfl⟩
  · intro a _ b _ he
    simpa using congrArg Nat.sqrt he
  · intro m hm
    obtain ⟨hm',d,rfl⟩ := Finset.mem_filter.mp hm
    obtain ⟨hd,hn⟩ := Nat.mem_divisors.mp hm'
    have hp : 1 ≤ d := by
      by_contra! h0
      have hz : d = 0 := by omega
      simp [hz,hn] at hd
    have hle : d ≤ d^2 := by nlinarith
    exact ⟨d,Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr
      ⟨hp,hle.trans (Nat.le_of_dvd (Nat.pos_of_ne_zero hn) hd)⟩,hd⟩,rfl⟩
  · intro d _
    rw [doubled_at]

theorem abs_eq (n : ℕ) : |E31.Box.q (invCoeff true) (coeff true) n| =
    |invCoeff true n| := by
  rw [← square_sum,q,← signed_cast,ArithmeticFunction.intCoe_apply,ArithmeticFunction.intCoe_apply,
    ← Int.cast_abs,← Int.cast_abs,abs_Q]

theorem flipped_at (z n : ℕ) :
    flipped z n = (-1 : ℝ)^(count z n) * invCoeff true n := by
  rw [flipped,ArithmeticFunction.intCoe_apply,flip_identity,← signed_cast,
    ArithmeticFunction.intCoe_apply]
  push_cast
  rfl

theorem correction {z : ℕ} (hz : 23 ≤ z) :
    flipped z * (↑(Den kind z) : ArithmeticFunction ℝ) =
      q * (↑(Num kind z) : ArithmeticFunction ℝ) := by
  have hr : ∀ p, kind p = .ramified → p ≤ z := by
    intro p h
    by_cases hp : p = 23
    · exact hp ▸ hz
    · unfold kind at h
      split_ifs at h
  rw [flipped,q,← ArithmeticFunction.intCoe_mul,← ArithmeticFunction.intCoe_mul,
    GaoRational31.correction kind z hr]

theorem turn31 : kind 31 = .turn := by
  have hp : Nat.Prime 31 := by decide
  have h : Rule (31 : ℤ) (false,1) := from_other
    (other_balance (x := -4) (y := 1) (by norm_num) (by decide) (by decide) (by decide))
  have h' := first_regular hp (by simpa using h : Rule (↑(31 : ℕ) : ℤ) (false,1))
  norm_num [kind,h'.1,h'.2,S3Windows.parity,S3Windows.paint]

theorem inert37 : kind 37 = .inert := by
  have hi : Inert 37 := by
    intro t hd
    have h : ∀ x : ZMod 37, x^2+23 ≠ 0 := by decide
    apply h (t : ZMod 37)
    have h' := (ZMod.intCast_zmod_eq_zero_iff_dvd (t^2+23 : ℤ) 37).mpr hd
    push_cast at h'
    exact h'
  have hp : Nat.Prime 37 := by decide
  have hr : Rule (37 : ℤ) (true,0) := from_inert (by norm_num) (by decide) hi
  have h' := first_regular hp (by simpa using hr : Rule (↑(37 : ℕ) : ℤ) (true,0))
  norm_num [kind,h'.1,S3Windows.parity]

theorem examples (z : ℕ) :
    E31.Box.q (invCoeff true) (coeff true) 961 = 1 ∧ invCoeff true 961 = 1 ∧
    E31.Box.q (invCoeff true) (coeff true) 1369 = 1 ∧ invCoeff true 1369 = -1 ∧
    count z 961 = 0 ∧ count z 1369 = 0 := by
  have h31 := (square_sample kind (by decide : Nat.Prime 31)).1 turn31
  have h37 := (square_sample kind (by decide : Nat.Prime 37)).2 inert37
  rw [← square_sum,← square_sum,← signed_cast,q]
  change ((Q kind (31^2) : ℤ) : ℝ) = 1 ∧
    ((LocalOrders31.muSigned kind (31^2) : ℤ) : ℝ) = 1 ∧
    ((Q kind (37^2) : ℤ) : ℝ) = 1 ∧
    ((LocalOrders31.muSigned kind (37^2) : ℤ) : ℝ) = -1 ∧
    count z (31^2) = 0 ∧ count z (37^2) = 0
  rw [h31.1,h31.2,h37.1,h37.2,count_square z (by decide : Nat.Prime 31),
    count_square z (by decide : Nat.Prime 37)]
  norm_num

/-- Signed rational parity on arbitrary finite windows, with the zero-count row retained. -/
theorem project (z : ℕ) (s : Finset ℕ) (w : ℕ → ℝ) :
    (∑ n ∈ s, invCoeff true n * w n) + (∑ n ∈ s, flipped z n * w n) =
      2 * (∑ n ∈ s with Even (count z n) ∧ 0 < count z n, invCoeff true n * w n) +
      2 * (∑ n ∈ s with count z n = 0, invCoeff true n * w n) := by
  simp only [flipped_at,mul_assoc]
  exact GaoParity31.ideal_even s (count z) (fun n => invCoeff true n * w n)

/-- Even knowing every rational threshold count cannot recover the signed coefficient
as a multiple of the squarefree ideal coefficient depending on that profile alone. -/
theorem no_profile :
    ¬∃ f : (ℕ → ℕ) → ℝ, ∀ n, invCoeff true n =
      f (fun z => count z n) * E31.Box.q (invCoeff true) (coeff true) n := by
  rintro ⟨f,h⟩
  obtain ⟨h1,h2,h3,h4,_⟩ := examples 0
  have he : (fun z => count z 961) = (fun z => count z 1369) := by
    funext z
    obtain ⟨_,_,_,_,ha,hb⟩ := examples z
    exact ha.trans hb.symm
  have ha := h 961
  have hb := h 1369
  rw [h1,h2,he,mul_one] at ha
  rw [h3,h4,mul_one] at hb
  exact (by norm_num : (1 : ℝ) ≠ -1) (ha.trans hb.symm)

end ActualGao31

#print axioms ActualGao31.signed_cast
#print axioms ActualGao31.doubled_at
#print axioms ActualGao31.doubled_off
#print axioms ActualGao31.square_identity
#print axioms ActualGao31.square_factor
#print axioms ActualGao31.square_sum
#print axioms ActualGao31.abs_eq
#print axioms ActualGao31.flipped_at
#print axioms ActualGao31.correction
#print axioms ActualGao31.turn31
#print axioms ActualGao31.inert37
#print axioms ActualGao31.examples

#print axioms ActualGao31.project
#print axioms ActualGao31.no_profile
