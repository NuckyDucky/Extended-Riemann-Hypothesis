import PrimeOrbFrame29

/-!
# A pair of intersecting strips

One strip reserves the columns d. The other uses an ordered independent
family x on the first coordinate. The two supports in the second
coordinate will be disjoint, imposed in the second integer box.
-/
noncomputable section
namespace PrimeOrb.Flags
open Finset FieldTarget FieldTarget.AxisTables FieldTarget.CylinderTest
open OAI.NumberTheory.Transcendence.Tensor.Diagonal.Crossing
open PrimeOrb.Ordered (Steps earlier tri card_steps twice_tri)
attribute [local instance 2000] instDecidableEqFin
set_option linter.concreteInstances false
set_option maxHeartbeats 1900000
set_option maxRecDepth 7500
variable {w b h m l r : ℕ} {P Q : Type}


abbrev Var (w m : ℕ) := (Fin m × Label w) ⊕ (Fin m × Label w)
abbrev Data (w m : ℕ) := Var w m → ℤ
def Y (z : Data w m) : Columns w m := fun j a => z (.inl (j,a))
def G (z : Data w m) : Columns w m := fun j a => z (.inr (j,a))

def mask (d : Fin m → Label w) (x : Columns w m) (z : Data w m) (p : Pair w) : ℤ :=
  (∑ j, if d j = p.2 then Y z j p.1 else 0) + ∑ j, x j p.1 * G z j p.2

def coeff (d : Fin m → Label w) (x : Columns w m) (U : Form w) : Data w m :=
  Sum.elim (fun t => U t.2 (d t.1)) (fun t => ∑ a, x t.1 a * U a t.2)

theorem pair_mask (d : Fin m → Label w) (x : Columns w m) (z : Data w m) (U : Form w) :
    ∑ p : Pair w, mask d x z p * U p.1 p.2 =
      (∑ j, ∑ a, Y z j a * U a (d j)) + ∑ j, ∑ b, G z j b * ∑ a, x j a * U a b := by
  simp only [mask,add_mul,sum_add_distrib,sum_mul]
  congr 1
  · rw [sum_comm]
    apply sum_congr rfl
    intro j _
    rw [Fintype.sum_prod_type]
    simp [ite_mul]
  · rw [sum_comm]
    apply sum_congr rfl
    intro j _
    rw [Fintype.sum_prod_type,sum_comm]
    apply sum_congr rfl
    intro a _
    rw [mul_sum]
    exact sum_congr rfl fun u _ => by dsimp; ring

theorem eval (d : Fin m → Label w) (x : Columns w m) (z : Data w m) (U : Form w) :
    ∑ p : Pair w, mask d x z p * U p.1 p.2 = ∑ v, z v * coeff d x U v := by
  rw [pair_mask,Fintype.sum_sum_type,Fintype.sum_prod_type,Fintype.sum_prod_type]
  rfl

theorem reflected (d : Fin m → Label w) (x : Columns w m) (z : Data w m)
    (A B : Label w → ℤ) :
    ∑ p : Pair w, mask d x z p * (A p.1 * B p.2) =
      (∑ j, (∑ a, Y z j a * A a) * B (d j)) +
        ∑ j, (∑ a, x j a * A a) * ∑ u, G z j u * B u := by
  rw [pair_mask d x z (fun a u => A a * B u)]
  congr 1
  · simp only [sum_mul,mul_assoc]
  · apply sum_congr rfl
    intro j _
    rw [mul_sum]
    apply sum_congr rfl
    intro u _
    simp only [sum_mul,mul_sum]
    exact sum_congr rfl fun a _ => by ring

theorem bound_coeff (d : Fin m → Label w) (x : Columns w m) (U : Form w)
    (hx : ∀ j a, |x j a| ≤ 2^(b*w)) (hU : ∀ a u, |U a u| ≤ 2^w) :
    ∀ v, |coeff d x U v| ≤ 2^((b+2)*w) := by
  rintro (t|t)
  · change |U t.2 (d t.1)| ≤ _
    exact (hU _ _).trans (pow_le_pow_right₀ (by decide) (by nlinarith))
  · change |∑ a, x t.1 a * U a t.2| ≤ _
    apply (abs_sum_le_sum_abs ..).trans
    calc
      _ ≤ ∑ _ : Label w, (2:ℤ)^(b*w) * 2^w := by
        refine sum_le_sum fun j _ => ?_
        rw [abs_mul]
        exact mul_le_mul (hx _ _) (hU _ _) (abs_nonneg _) (by positivity)
      _ = _ := by
        simp only [sum_const,card_univ,Label,Fintype.card_fin,nsmul_eq_mul,
          Nat.cast_pow,Nat.cast_ofNat,← pow_add]
        congr 1
        ring

theorem bound_mask (d : Fin m → Label w) (x : Columns w m) (z : Data w m)
    (hw : 0 < w) (hm : m ≤ 2^w) (hx : ∀ j a, |x j a| ≤ 2^(b*w))
    (hz : ∀ v, |z v| ≤ 2^(h*w)) :
    ∀ p, |mask d x z p| ≤ 2^((h+b+2)*w) := by
  intro p
  have part (y : Fin m → ℤ) (hy : ∀ j, |y j| ≤ 2^((h+b)*w)) :
      |∑ j, y j| ≤ 2^((h+b+1)*w) := by
    apply (abs_sum_le_sum_abs ..).trans
    refine (sum_le_sum fun j _ => hy j).trans ?_
    rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,add_mul (h+b) 1,
      one_mul,pow_add,mul_comm]
    exact mul_le_mul_of_nonneg_left (by exact_mod_cast hm) (by positivity)
  have e : (2:ℤ)^((h+b+1)*w) + 2^((h+b+1)*w) ≤ 2^((h+b+2)*w) := by
    rw [← two_mul, ← pow_succ']
    exact pow_le_pow_right₀ (by decide) (by nlinarith)
  apply (abs_add_le ..).trans
  refine le_trans (add_le_add (part _ ?_) (part _ ?_)) e
  · intro j
    split
    · exact (hz (.inl (j,p.1))).trans (pow_le_pow_right₀ (by decide)
        (Nat.mul_le_mul_right _ (by omega)))
    · simp
  · intro j
    rw [abs_mul,add_mul,pow_add,mul_comm ((2:ℤ)^(h*w))]
    exact mul_le_mul (hx _ _) (hz (.inr (j,p.2))) (abs_nonneg _) (by positivity)

def row (j : Fin m) (W : Label w → ℤ) (a : Fin m × Label w) :=
  if a.1 = j then W a.2 else 0

def firstRow (j : Fin m) (W : Label w → ℤ) : Data w m := Sum.elim (row j W) (fun _ => 0)
def secondRow (j : Fin m) (W : Label w → ℤ) : Data w m := Sum.elim (fun _ => 0) (row j W)

theorem eval_first (z : Data w m) (j : Fin m) (W : Label w → ℤ) :
    ∑ v, z v * firstRow j W v = ∑ a, Y z j a * W a := by
  rw [Fintype.sum_sum_type,Fintype.sum_prod_type]
  simp only [firstRow,Sum.elim_inl,Sum.elim_inr,mul_zero,sum_const_zero,add_zero]
  rw [sum_comm]
  simp [row,Y,mul_ite]

theorem eval_second (z : Data w m) (j : Fin m) (W : Label w → ℤ) :
    ∑ v, z v * secondRow j W v = ∑ a, G z j a * W a := by
  rw [Fintype.sum_sum_type]
  simp only [secondRow,Sum.elim_inl,Sum.elim_inr,mul_zero,sum_const_zero,zero_add]
  rw [Fintype.sum_prod_type]
  rw [sum_comm]
  simp [row,G,mul_ite]

theorem bound_first (j : Fin m) (W : Label w → ℤ) (hW : ∀ a, |W a| ≤ 2^h) :
    ∀ v, |firstRow j W v| ≤ 2^h := by
  rintro (v|v)
  · change |if v.1 = j then W v.2 else 0| ≤ _
    split
    · exact hW _
    · simp
  · simp [firstRow]

theorem bound_second (j : Fin m) (W : Label w → ℤ) (hW : ∀ a, |W a| ≤ 2^h) :
    ∀ v, |secondRow j W v| ≤ 2^h := by
  rintro (v|v)
  · simp [secondRow]
  · change |if v.1 = j then W v.2 else 0| ≤ _
    split
    · exact hW _
    · simp
end PrimeOrb.Flags
end
#print axioms PrimeOrb.Flags.eval
#print axioms PrimeOrb.Flags.reflected
#print axioms PrimeOrb.Flags.bound_mask
