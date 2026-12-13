import CylinderProducts

/-!
# Signed contrasts across opposite letters

The same two functions on letters are applied to every summand.
A common matrix background can disappear before the rank is taken.
-/
noncomputable section
open Finset Filter
open OAI.NumberTheory.Transcendence.Tensor.Diagonal.Crossing
open scoped Classical

namespace FieldTarget.CylinderTest
open AxisTables


variable {w r : ℕ}

def outer (g h : Label w → ℤ) (p : Pair w) := g p.1 * h p.2

def combine (t : Term w) (g h : Label w → ℤ) : Term w :=
  { t with
    t₁ := fun _ i y => ∑ a, g a * t.t₁ a i y
    t₃ := fun _ k x => ∑ c, h c * t.t₃ c k x }

private theorem interchange {I J K L P : Type}
    [Fintype I] [Fintype J] [Fintype K] [Fintype L] [Fintype P]
    (f : P → I → J → K → L → ℤ) :
    (∑ p, ∑ i, ∑ j, ∑ k, ∑ l, f p i j k l) =
        ∑ i, ∑ j, ∑ k, ∑ l, ∑ p, f p i j k l := by
  have e : (∑ p, ∑ x : I × J × K × L, f p x.1 x.2.1 x.2.2.1 x.2.2.2) =
      ∑ x : I × J × K × L, ∑ p, f p x.1 x.2.1 x.2.2.1 x.2.2.2 := sum_comm
  simpa only [Fintype.sum_prod_type] using e

theorem combine_eq (t : Term w) (g h : Label w → ℤ) (b d : Label w) :
    measure (outer g h) (read t) b d = (combine t g h).contract 0 b 0 d := by
  simp only [measure,read,Term.contract,outer,combine,mul_sum]
  rw [interchange]
  refine sum_congr rfl fun _ _ => sum_congr rfl fun _ _ =>
    sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => ?_
  simp only [Fintype.sum_prod_type,sum_mul]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

private theorem unit_prod {a b : ℤ} (ha : |a| ≤ 1) (hb : |b| ≤ 1) : |a*b| ≤ 1 := by
  rw [abs_mul]
  exact (mul_le_mul ha hb (abs_nonneg _) (by norm_num)).trans (by norm_num)

def weight (t : Term w) (g h : Label w → ℤ) := cost (combine t g h) 0

theorem contrast (hw : 0 < w) (t : Fin r → Term w) (ht : ∀ j, Binary (t j))
    (g h : Label w → ℤ) (hg : ∀ a, |g a| ≤ 1) (hh : ∀ a, |h a| ≤ 1)
    (live : tr (outer g h) ≠ 0)
    (low : 2 * ∑ j, weight (t j) g h ≤ 2^w) : Separates 18 t := by
  have left (j : Fin r) (i : Label (t j).u) (y : Label (t j).v) :
      |(combine (t j) g h).t₁ 0 i y| ≤ 2^w := by
    apply le_trans (b := 2^w * 1)
    · exact vector_bound fun a => unit_prod (hg a) ((ht j).1 a i y)
    · simp
  have right (j : Fin r) (k : Label (t j).u) (x : Label (t j).v) :
      |(combine (t j) g h).t₃ 0 k x| ≤ 2^w := by
    apply le_trans (b := 2^w * 1)
    · exact vector_bound fun c => unit_prod (hh c) ((ht j).2.2.1 c k x)
    · simp
  obtain ⟨f,bound,hz,q,ne⟩ := annihilate hw (fun j => combine (t j) g h) 0
    left (fun j => (ht j).2.1) right low
  refine ⟨liftTest (outer g h) f q,fun x => ?_,fun j => ?_,?_⟩
  · unfold liftTest
    split
    · rw [abs_mul,show 18*w = 6*(w+2*w) by omega]
      apply le_trans (mul_le_mul (bound _) (unit_prod (hg _) (hh _)) (abs_nonneg _) (by positivity))
      simp
    · simp
  · rw [pairing]
    simp_rw [combine_eq]
    exact hz j q
  · rw [pairing]
    simpa only [ideal,mul_ite,mul_zero,sum_ite_eq',mem_univ,ite_true] using
      (show ∑ b, f b * (if b = q then tr (outer g h) else 0) ≠ 0 by
        simpa [mul_ite] using mul_ne_zero ne live)

theorem exponential_contrast (hw : 0 < w) (t : Fin r → Term w) (ht : ∀ j, Binary (t j))
    (g h : Label w → ℤ) (hg : ∀ a, |g a| ≤ 1) (hh : ∀ a, |h a| ≤ 1)
    (live : tr (outer g h) ≠ 0)
    (R : ℕ) (ranks : ∀ j, weight (t j) g h ≤ R)
    (few : 2*r*R ≤ 2^w) : Separates 18 t := by
  apply contrast hw t ht g h hg hh live
  refine le_trans (Nat.mul_le_mul_left _ (sum_le_sum fun j _ => ranks j)) ?_
  simpa [mul_assoc] using few

end FieldTarget.CylinderTest
end

#print axioms FieldTarget.CylinderTest.combine_eq
#print axioms FieldTarget.CylinderTest.contrast
#print axioms FieldTarget.CylinderTest.exponential_contrast
