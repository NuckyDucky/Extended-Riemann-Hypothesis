import LiuTriangles

namespace Swap29
open FieldTarget CylinderWeilTrace
set_option maxHeartbeats 4000000
set_option maxRecDepth 10000

def swapSet : Finset RootPerm := Finset.univ.filter fun h => s3StandardTrace h = 0
def N (g : RootPerm) : ℤ := ∑ h ∈ swapSet, if g*h = h*g then 0 else 1

theorem s3_swap_commutator_mark : ∀ g : RootPerm, N g - 2 = -s3StandardTrace g := by
  decide +kernel

theorem slots : ∀ g h : RootPerm, g*h ≠ h*g → ∀ i, (g*h) i ≠ (h*g) i := by
  decide +kernel

def P (g : RootPerm) : Matrix (Fin 3) (Fin 3) ℤ :=
  Matrix.of fun i j => if g j = i then 1 else 0

def energy (g h : RootPerm) : ℤ :=
  ∑ i, ∑ j, (P (g*h) i j - P (h*g) i j)^2

theorem pair : ∀ g h : RootPerm, energy g h = if g*h = h*g then 0 else 6 := by
  decide +kernel

theorem total (g : RootPerm) : ∑ h ∈ swapSet, energy g h = 6 * N g := by
  unfold N
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro h _
  rw [pair]
  split <;> norm_num

theorem squareTurn : ∀ g : RootPerm, N (g^2) = N g * (N g - 2) ∧
    N (g^2) = 1 + (Equiv.Perm.sign g : ℤˣ).val - s3StandardTrace g := by
  decide +kernel

def readPower (g : RootPerm) (r : ZMod 12) (k : ℕ) : ℤ :=
  if r^k = 1 then 8 * (N (g^k) - 2) else 0

theorem power (g : RootPerm) (r : ZMod 12) (k : ℕ) :
    readPower g r k = powerMark g r k := by
  simp [readPower, powerMark, s3_swap_commutator_mark]

theorem weighted (S : Finset Nat.Primes) (w : Nat.Primes → ℝ)
    (g : Nat.Primes → RootPerm) (k : Nat.Primes → ℕ) :
    (∑ p ∈ S.filter (fun p => ¬ p.val ∣ 276), w p * (readPower (g p) p.val (k p) : ℝ)) =
    ∑ p ∈ S.filter (fun p => ¬ p.val ∣ 276), w p * (powerMark (g p) p.val (k p) : ℝ) := by
  simp only [power]

open FieldTarget.LiuTriangles in
theorem projection :
    (Matrix.of fun g h : G => (readPower (g.1⁻¹ * h.1) (↑(g.2⁻¹ * h.2)) 1 : ℝ)) =
      (-24 : ℝ) • proj := by
  simp only [power]
  exact relative

#print axioms s3_swap_commutator_mark
#print axioms slots
#print axioms total
#print axioms squareTurn
#print axioms weighted
#print axioms projection
theorem sharpRows : ∀ g : RootPerm,
    0 ≤ N (g^2) ∧ 3*N g - 6 ≤ N (g^2) ∧ N (g^2) ≤ N g := by
  decide +kernel
#print axioms sharpRows
end Swap29

