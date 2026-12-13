import CylinderRank

/-!
# Opposite letters as a signed matrix measurement

Apply one integral matrix to sites 1 and 3 of every summand at once.
The ideal crossing becomes its trace times the identity on sites 2 and 4.
A deficient joint column space gives a short signed test on the original
ordered words. The weights of the input matrix can grow polynomially.
-/
noncomputable section
open Finset Filter
open OAI.NumberTheory.Transcendence.Tensor.Diagonal.Crossing
open scoped Classical

namespace FieldTarget.CylinderTest
open AxisTables


variable {w r B : ℕ}

def measure (F : Pair w → ℤ) (Y : Quad w → ℤ) (b d : Label w) : ℤ :=
  ∑ p : Pair w, F p * Y ((p.1,b),(p.2,d))

def tr (F : Pair w → ℤ) := ∑ a, F (a,a)

theorem ideal (F : Pair w → ℤ) (b d : Label w) :
    measure F target b d = if b = d then tr F else 0 := by
  by_cases eq : b = d
  · simp [measure,target,Fintype.sum_prod_type,eq,tr]
  · simp [measure,target,eq]

def joint (t : Fin r → Term w) (F : Pair w → ℤ) (b : Label w)
    (k : Fin r × Label w) : ℤ := measure F (read (t k.1)) b k.2

theorem size_joint (t : Fin r → Term w) (ht : ∀ j, Binary (t j))
    (F : Pair w → ℤ) (size : ∀ p, |F p| ≤ 2^(B*w)) (b : Label w) (k : Fin r × Label w) :
    |joint t F b k| ≤ 2^((B+4)*w) := by
  unfold joint measure
  apply (abs_sum_le_sum_abs ..).trans
  refine le_trans (sum_le_sum (s := univ) (fun p _ => ?_ :
    ∀ p : Pair w, p ∈ univ →
    |F p * read (t k.1) ((p.1,b),(p.2,k.2))| ≤ 2^(B*w) * 2^(2*w))) ?_
  · rw [abs_mul]
    exact mul_le_mul (size p) (read_bound _ (ht _) _) (abs_nonneg _) (by positivity)
  rw [sum_const,card_univ,card_pair,nsmul_eq_mul]
  push_cast
  rw [← pow_add,← pow_add,show 2*w+(B*w+2*w) = (B+4)*w by ring]

def liftTest (F : Pair w → ℤ) (f : Label w → ℤ) (q : Label w) (x : Quad w) : ℤ :=
  if x.2.2 = q then f x.1.2 * F (x.1.1,x.2.1) else 0

theorem pairing (F : Pair w → ℤ) (f : Label w → ℤ) (q : Label w) (Y : Quad w → ℤ) :
    ∑ x, liftTest F f q x * Y x = ∑ b, f b * measure F Y b q := by
  simp only [liftTest,measure,Fintype.sum_prod_type,ite_mul,zero_mul,
    sum_ite_eq',mem_univ,ite_true,mul_sum,mul_assoc]
  rw [sum_comm]

theorem project (hw : 0 < w) (t : Fin r → Term w) (ht : ∀ j, Binary (t j))
    (F : Pair w → ℤ) (size : ∀ p, |F p| ≤ 2^(B*w)) (live : tr F ≠ 0)
    (low : 2 * dim (joint t F) ≤ 2^w) : Separates (7*B+24) t := by
  have card : Fintype.card (Label w) = 2^w := Fintype.card_fin _
  obtain ⟨f,bound,hz,q,ne⟩ := null (w := (B+4)*w) (by positivity)
    (by rw [card]; apply Nat.pow_le_pow_right (by decide); nlinarith)
    (joint t F) (size_joint t ht F size) (by rwa [card])
  refine ⟨liftTest F f q,fun x => ?_,fun j => ?_,?_⟩
  · unfold liftTest
    split
    · rw [abs_mul,show (7*B+24)*w = 6*((B+4)*w) + B*w by ring,pow_add]
      exact mul_le_mul (bound _) (size _) (abs_nonneg _) (by positivity)
    · simp
  · rw [pairing]
    exact hz (j,q)
  · rw [pairing]
    simpa only [ideal,mul_ite,mul_zero,sum_ite_eq',mem_univ,ite_true] using
      (show ∑ b, f b * (if b = q then tr F else 0) ≠ 0 by
        simpa [mul_ite] using mul_ne_zero ne live)

end FieldTarget.CylinderTest
end

#print axioms FieldTarget.CylinderTest.ideal
#print axioms FieldTarget.CylinderTest.size_joint
#print axioms FieldTarget.CylinderTest.pairing
#print axioms FieldTarget.CylinderTest.project
