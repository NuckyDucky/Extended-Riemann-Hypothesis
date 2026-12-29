import PrimeOrbQuaternionTest29

/-!
# Paired vector arrays on the adjacent trace cut

Sum the signed fourth coefficients, retaining cancellation. The mark
on the original input is the integer sum of the outer products.
-/
noncomputable section
namespace PrimeOrb.QuaternionScan
open FieldTarget FieldTarget.AxisTables FieldTarget.CylinderTest
open FieldTarget.CylinderThesis.Triad (s s_pos)
open FieldTarget.Spire.Block (base)
open OAI.NumberTheory.Transcendence.Tensor.Diagonal.Crossing
open Finset
set_option maxRecDepth 5000
set_option maxHeartbeats 1200000

variable {I J A Z : Type} [Fintype I] [Fintype J] [Fintype A] [Fintype Z]

def ray (u x : I → ℤ) (v y : J → ℤ) : ℝ := (diff (scan u x) (balanced v y)).imI

theorem ray_eq (u x : I → ℤ) (v y : J → ℤ) :
    ray u x v y = 4*s*((pairing u x * pairing v y : ℤ) : ℝ) := by
  obtain ⟨_,hb⟩ := closed_balanced v y
  rw [ray,difference (closed_scan u x) hb,Int.cast_mul]
  simp only [base]
  ring

def mark (u : A → I → ℤ) (v : A → J → ℤ) (p : I × J) : ℤ :=
  ∑ a, u a p.1 * v a p.2

def total (u : A → I → ℤ) (v : A → J → ℤ) (L : Z → I → ℤ) (R : Z → J → ℤ) : ℝ :=
  ∑ a, ∑ z, ray (u a) (L z) (v a) (R z)

theorem contracted (u : I → ℤ) (v : J → ℤ) (L : Z → I → ℤ) (R : Z → J → ℤ) :
    (∑ z, pairing u (L z) * pairing v (R z)) =
    ∑ x, ∑ y, u x * v y * ∑ z, L z x * R z y := by
  simp only [pairing,Finset.sum_mul]
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine sum_congr rfl fun x _ => ?_
  rw [Finset.sum_comm]
  exact sum_congr rfl fun y _ => sum_congr rfl fun z _ => by ring

theorem total_eq (u : A → I → ℤ) (v : A → J → ℤ)
    (L : Z → I → ℤ) (R : Z → J → ℤ) (g : I × J → ℤ)
    (fac : ∀ x y, g (x,y) = ∑ z, L z x * R z y) :
    total u v L R = 4*s*(pairing (mark u v) g : ℝ) := by
  have h : (∑ a, ∑ z, pairing (u a) (L z) * pairing (v a) (R z)) =
      pairing (mark u v) g := by
    simp_rw [contracted]
    rw [pairing,Fintype.sum_prod_type,Finset.sum_comm]
    refine sum_congr rfl fun x _ => ?_
    rw [Finset.sum_comm]
    refine sum_congr rfl fun y _ => ?_
    rw [mark,fac,Finset.sum_mul]
  simp only [total,ray_eq,← Finset.mul_sum,← Int.cast_sum,h]

theorem total_zero (u : A → I → ℤ) (v : A → J → ℤ)
    (L : Z → I → ℤ) (R : Z → J → ℤ) (g : I × J → ℤ)
    (fac : ∀ x y, g (x,y) = ∑ z, L z x * R z y) :
    total u v L R = 0 ↔ pairing (mark u v) g = 0 := by
  rw [total_eq u v L R g fac,mul_eq_zero]
  simp [(mul_pos (show (0:ℝ) < 4 by norm_num) s_pos).ne']

variable {w r : ℕ}

def up (t : Term w) (z : Pair t.v) (x : Pair w) : ℤ :=
  CylinderShop.top t x.1 x.2 z.1 z.2

def down (t : Term w) (z : Pair t.v) (x : Pair w) : ℤ :=
  CylinderShop.bottom t x.1 x.2 z.2 z.1

def pin (z x : Pair w) : ℤ := if z = x then 1 else 0

theorem terms (u v : A → Pair w → ℤ) (t : Term w) :
    total u v (up t) (down t) = 0 ↔ pairing (mark u v) (read t) = 0 :=
  total_zero u v _ _ _ (fun _ _ => CylinderShop.trace_split t _ _ _ _)

theorem crossed (u v : A → Pair w → ℤ) :
    total u v pin pin = 0 ↔ pairing (mark u v) target = 0 := by
  apply total_zero
  intro x y
  rw [Finset.sum_eq_single x]
  · simp [pin,target,Prod.ext_iff]
  · intro z _ ne
    simp [pin,ne]
  · simp

def Witness (t : Fin r → Term w) (u v : A → Pair w → ℤ) : Prop :=
  (∀ j, total u v (up (t j)) (down (t j)) = 0) ∧ total u v pin pin ≠ 0

theorem to_test (C : ℕ) (t : Fin r → Term w) (u v : A → Pair w → ℤ)
    (bd : ∀ p, |mark u v p| ≤ 2^(C*w)) (good : Witness t u v) : Separates C t := by
  exact ⟨mark u v,bd,fun j => (terms u v _).mp (good.1 j),
    fun h => good.2 ((crossed u v).mpr h)⟩

theorem budget (C : ℕ) (t : Fin r → Term w) (u v : A → Pair w → ℤ)
    (b c : A → ℤ) (bu : ∀ a x, |u a x| ≤ b a) (bv : ∀ a y, |v a y| ≤ c a)
    (cost : ∑ a, b a * c a ≤ 2^(C*w)) (good : Witness t u v) : Separates C t := by
  refine to_test C t u v (fun p => ?_) good
  apply le_trans _ cost
  unfold mark
  refine (Finset.abs_sum_le_sum_abs ..).trans (sum_le_sum fun a _ => ?_)
  rw [abs_mul]
  exact mul_le_mul (bu _ _) (bv _ _) (abs_nonneg _) ((abs_nonneg _).trans (bu a p.1))

theorem pinned (v : Pair w → Pair w → ℤ) (p : Quad w) :
    mark pin v p = v p.1 p.2 := by simp [mark,pin,ite_mul]

/-- The left array can be fixed once at the coordinate vectors. -/
theorem array_iff (C : ℕ) (t : Fin r → Term w) :
    Separates C t ↔ ∃ v : Pair w → Pair w → ℤ,
      (∀ x y, |v x y| ≤ 2^(C*w)) ∧ Witness t pin v := by
  constructor
  · rintro ⟨f,b,h,z⟩
    let v := fun x y => f (x,y)
    have e : mark pin v = f := funext fun p => pinned v p
    refine ⟨v,fun x y => b (x,y),fun j => (terms pin v _).mpr ?_,
      fun h0 => z ?_⟩
    · rw [e]
      exact h j
    · have q := (crossed pin v).mp h0
      rw [e] at q
      exact q
  · rintro ⟨v,b,h⟩
    exact to_test C t pin v (fun p => by rw [pinned]; exact b _ _) h

end PrimeOrb.QuaternionScan
end

#print axioms PrimeOrb.QuaternionScan.total_eq
#print axioms PrimeOrb.QuaternionScan.budget
#print axioms PrimeOrb.QuaternionScan.to_test
#print axioms PrimeOrb.QuaternionScan.array_iff
