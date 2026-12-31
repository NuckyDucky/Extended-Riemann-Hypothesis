import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

noncomputable section
namespace Orb30
open MvPolynomial Finset
open scoped Classical
set_option maxHeartbeats 1200000
variable {I K : Type} {k : ℕ}

/-- Restriction to the support of a single monomial preserves its coefficient. -/
theorem support_cut (P : MvPolynomial I ℝ)
    (h : ∀ s : Finset I, s.card < k → ∀ x : I → ℝ, (∀ i ∉ s, x i = 0) → eval x P = 0)
    (e : I →₀ ℕ) (he : e.support.card < k) :
    P.coeff e = 0 := by
  let f : e.support → I := Subtype.val
  have hf : Function.Injective f := Subtype.val_injective
  have hz : killCompl hf P = 0 := by
    apply MvPolynomial.funext
    intro x
    rw [map_zero]
    unfold killCompl
    rw [aeval_eq_eval₂Hom,map_eval₂Hom]
    have eq : (eval x).comp (algebraMap ℝ (MvPolynomial e.support ℝ)) = RingHom.id ℝ := by
      apply RingHom.ext
      intro r
      simp
    rw [eq,coe_eval₂Hom,eval₂_id]
    refine h e.support he _ ?_
    intro i hi
    have hn : i ∉ Set.range f := by
      rintro ⟨j,rfl⟩; exact hi j.property
    simp [hn]
  have he' : (↑e.support : Set I) ⊆ Set.range f := fun i hi => ⟨⟨i,hi⟩,rfl⟩
  have H := coeff_killCompl (p:=P) (hf:=hf) (s:=Finsupp.comapDomain f e hf.injOn)
  rw [Finsupp.mapDomain_comapDomain f hf e he',hz] at H
  simpa using H.symm

theorem support_order (P : MvPolynomial I ℝ)
    (h : ∀ s : Finset I, s.card < k → ∀ x : I → ℝ, (∀ i ∉ s, x i = 0) → eval x P = 0)
    (v : I → ℝ) (n : ℕ) (hn : n < k) :
    (eval₂Hom Polynomial.C (fun i => Polynomial.C (v i) * Polynomial.X) P).coeff n = 0 := by
  conv_lhs => rw [P.as_sum,map_sum,Polynomial.finsetSum_coeff]
  apply sum_eq_zero
  intro e he
  have H : k ≤ e.support.card := by
    by_contra! hlt
    exact (mem_support_iff.mp he) (support_cut P h e hlt)
  have hd : n < ∑ i ∈ e.support, e i := by
    refine (hn.trans_le H).trans_le ?_
    simpa using sum_le_sum (s:=e.support) (f:=fun _ => (1:ℕ)) (g:=fun i => e i)
      (fun i hi => Nat.one_le_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp hi))
  rw [eval₂Hom_monomial]
  simp only [Finsupp.prod,mul_pow,prod_mul_distrib,Finset.prod_pow_eq_pow_sum,← mul_assoc]
  rw [Polynomial.coeff_mul_X_pow',ite_eq_right (by omega)]

theorem ordersupport [Fintype K] (W : K → I → ℤ) (P : MvPolynomial I ℤ)
    (h : ∀ (c : K → ℝ) (s : Finset I), s.card < k → ∀ x : I → ℝ,
      (∀ i ∉ s, x i = 0) →
      eval₂Hom (Int.castRingHom ℝ) (fun i => (∑ j, c j * W j i) + x i) P = 0)
    (c : K → ℝ) (v : I → ℝ) (n : ℕ) (hn : n < k) :
    (eval₂Hom (Int.castRingHom (Polynomial ℝ))
      (fun i => Polynomial.C (∑ j, c j * W j i) + Polynomial.C (v i) * Polynomial.X) P).coeff n = 0 := by
  let Q := eval₂Hom (Int.castRingHom (MvPolynomial I ℝ))
    (fun i => C (∑ j, c j * (W j i:ℝ)) + X i) P
  have hQ : ∀ s : Finset I, s.card < k → ∀ x : I → ℝ, (∀ i ∉ s, x i = 0) → eval x Q = 0 := by
    intro s hs x hx
    unfold Q
    rw [map_eval₂Hom]
    refine Eq.trans (eval₂Hom_congr (Subsingleton.elim _ _) ?_ rfl) (h c s hs x hx)
    funext i
    simp only [map_add,eval_C,eval_X]
  have H := support_order Q hQ v n hn
  unfold Q at H
  rw [map_eval₂Hom] at H
  convert H using 3
  apply eval₂Hom_congr
  · exact Subsingleton.elim _ _
  · funext i
    simp only [map_add,eval₂Hom_C,eval₂Hom_X']
  · rfl
#print axioms support_cut
#print axioms support_order
#print axioms ordersupport
end Orb30
end


namespace Orb30.Energy

/-- Length times complementary length, summed over the relevant two edges. -/
def cross (a b c d : ℕ) := (a+b)*(c+d) + (b+c)*(a+d)
def horiz (a b c d : ℕ) := a*(b+c+d) + c*(a+b+d)
def vert (a b c d : ℕ) := b*(a+c+d) + d*(a+b+c)

theorem gaps (a b c d : ℕ) :
    cross a b c d = horiz a b c d + 2*b*d ∧
    cross a b c d = vert a b c d + 2*a*c ∧
    horiz a b c d + vert a b c d = cross a b c d + (a+c)*(b+d) := by
  unfold cross horiz vert
  constructor
  · ring
  constructor <;> ring

theorem decrease {a b c d k u v : ℕ}
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d) (h : u+v ≤ k) :
    u*horiz a b c d + v*vert a b c d + 2*k ≤ k*cross a b c d := by
  obtain ⟨h1,h2,_⟩ := gaps a b c d
  have h3 : 2 ≤ 2*b*d := by nlinarith [Nat.mul_pos hb hd]
  have h4 : 2 ≤ 2*a*c := by nlinarith [Nat.mul_pos ha hc]
  have hx : 2 ≤ cross a b c d := by omega
  have hu := Nat.mul_le_mul_left u (show horiz a b c d ≤ cross a b c d - 2 by omega)
  have hv := Nat.mul_le_mul_left v (show vert a b c d ≤ cross a b c d - 2 by omega)
  have hs := Nat.mul_le_mul_right (cross a b c d - 2) h
  rw [add_mul] at hs
  have eq : k*cross a b c d = k*(cross a b c d - 2)+2*k := by
    rw [mul_comm 2,← mul_add,Nat.sub_add_cancel hx]
  omega

theorem attained {u v k : ℕ} (h : u+v=k) :
    u*horiz 1 1 1 1 + v*vert 1 1 1 1 + 2*k = k*cross 1 1 1 1 := by
  unfold horiz vert cross
  omega

theorem placement (k u v : ℕ) :
    let L := 2*k+1
    u*horiz 1 1 L L + v*vert 1 1 L L ≤ k*cross 1 1 L L ↔ u+v ≤ k := by
  intro L
  constructor
  · intro h
    by_contra! bad
    have e : vert 1 1 L L = horiz 1 1 L L := by unfold vert horiz; ring
    rw [e,← add_mul] at h
    have H := (Nat.mul_le_mul_right (horiz 1 1 L L) bad).trans h
    have hh : (k+1)*horiz 1 1 L L = k*cross 1 1 L L + 5*L+1 := by
      unfold horiz cross L
      ring
    change (k+1)*horiz 1 1 L L ≤ k*cross 1 1 L L at H
    rw [hh] at H
    omega
  · intro h
    have H := decrease (a:=1) (b:=1) (c:=L) (d:=L) (by decide) (by decide)
      (by unfold L; omega) (by unfold L; omega) h
    omega

#print axioms gaps
#print axioms decrease
#print axioms attained
#print axioms placement
end Orb30.Energy


namespace Orb30.Eight
open Finset
def y (j : ℕ) (i : Bool) : ℤ :=
  if j=7 then if i then 28 else 1 else if i then -4 else 0
noncomputable def c (j : ℕ) : ℝ := if j=7 then 7/8 else -1/8
def x (i : Bool) : ℤ := if i then 0 else 1
def w (i : Bool) : ℤ := if i then 32 else 1
noncomputable def a (j : ℕ) : ℝ := if j=8 then 0 else (j:ℝ)/8
def z (j : ℕ) (i : Bool) : ℤ := if j=8 then x i else if i then -4*(j:ℤ) else 0

theorem grid (j : ℕ) (hj : j ≤ 8) (i : Bool) :
    0 ≤ a j ∧ a j < 1 ∧ (j:ℝ)*x i/8 - a j*w i - z j i = 0 := by
  interval_cases j <;> cases i <;> norm_num [a,w,x,z]

theorem table :
    (∑ j ∈ range 8, c j) = 0 ∧ (∀ i, ∑ j ∈ range 8, y j i = x i) ∧
    ∀ j < 8, ∀ i, c j = a j - a (j+1) ∧ y j i = z (j+1) i - z j i ∧
      |c j| ≤ 1 ∧ (y j i:ℝ) - c j*w i = if i then 0 else 1/8 := by
  refine ⟨?_,?_,?_⟩
  · norm_num [sum_range_succ,c]
  · intro i; cases i <;> norm_num [sum_range_succ,y,x]
  · intro j hj i
    interval_cases j <;> cases i <;> norm_num [y,c,a,z,w,x]
#print axioms grid
#print axioms table
end Orb30.Eight

