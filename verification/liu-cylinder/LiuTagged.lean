import LiuDual
import CylinderCounterexampleLines
import CylinderDualPlanimeter

/-!
Use the existing painted-prime product and tagged Green edge with the exact
Gaussian weights. Only entering edges are sampled. A closing edge or expiry
would be another term.
-/
noncomputable section
namespace FieldTarget.LiuTagged
open LiuReading LiuParity LiuPrime CylinderCounterexampleLines

def product (D : ℕ) (δ T : ℝ) (i : ℕ) (S : Finset Nat.Primes) :=
  ∏ p ∈ S, layer (amp δ T i p * jump Q p.val)
    (amp δ T i p * jump (paintQ D) p.val)

/-- The two inner coordinates store the entire mass and its split part. -/
theorem product_eq (D : ℕ) (δ T : ℝ) (i : ℕ) (S : Finset Nat.Primes) :
    product D δ T i S = layer (∑ p ∈ S, amp δ T i p * jump Q p.val)
      (∑ p ∈ S, amp δ T i p * jump (paintQ D) p.val) := by
  unfold product
  induction S using Finset.induction_on with
  | empty => simp only [Finset.prod_empty, Finset.sum_empty]; rfl
  | @insert p S hp ih =>
    rw [Finset.prod_insert hp,ih,layer_mul,Finset.sum_insert hp,Finset.sum_insert hp]

theorem product_read (d D : ℕ) (δ T : ℝ) (i : ℕ) (S : Finset Nat.Primes) :
    let z := (product D δ T i S).snd
    z.fst - theta * z.snd - (1-theta/d) = reading d D δ T i S := by
  rw [product_eq]
  change (∑ p ∈ S, amp δ T i p * jump Q p.val) -
    theta * (∑ p ∈ S, amp δ T i p * jump (paintQ D) p.val) - (1-theta/d) = _
  rw [Finset.mul_sum,← Finset.sum_sub_distrib,reading]
  congr 1
  exact Finset.sum_congr rfl fun p _ => by unfold charge; ring

def edge (s d m n t : ℝ) : ℝ :=
  let X : DualNumber ℝ := ⟨t*s,0⟩
  let Y : DualNumber ℝ := ⟨t*d,t⟩
  let X' : DualNumber ℝ := ⟨t*(s+m),0⟩
  let Y' : DualNumber ℝ := ⟨t*(d+n),t⟩
  (X*Y'-Y*X').snd

theorem nonneg (δ T : ℝ) (i : ℕ) (p : Nat.Primes) : 0 ≤ amp δ T i p := by
  have hp : 0 ≤ (p.val:ℝ)-1 := sub_nonneg.mpr (by exact_mod_cast p.property.one_lt.le)
  unfold amp gaussian
  positivity

/-- At a Gaussian window the old tag removes the incoming state and the
transverse update. The first update is the integer determinant reading. -/
theorem entering (d D : ℕ) (δ T : ℝ) (i : ℕ) (S : Finset Nat.Primes)
    (s r n : Nat.Primes → ℝ) :
    (∑ p ∈ S, -edge (s p) (r p)
        (LiuDual.cost (LiuDual.paint (LiuDual.factorialTable D p.val)).det -
         LiuDual.cost (LiuDual.paint (LiuDual.factorialTable D (p.val-1))).det)
        (n p) (Real.sqrt (amp δ T i p))) - (1-theta/d) = reading d D δ T i S := by
  unfold reading
  congr 1
  apply Finset.sum_congr rfl
  intro p _
  have he (a b c e t : ℝ) : edge a b c e t = -t^2*c :=
    CylinderDualPlanimeter.tagged_jump a b c e t
  rw [he, LiuDual.prime_charge _ _ p.property, Real.sq_sqrt (nonneg δ T i p)]
  ring

end FieldTarget.LiuTagged
end

#print axioms FieldTarget.LiuTagged.product_read
#print axioms FieldTarget.LiuTagged.entering
