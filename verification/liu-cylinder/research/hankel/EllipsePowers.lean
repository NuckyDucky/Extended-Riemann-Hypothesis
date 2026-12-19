import EllipseHelix
import S3

/-!
Reconstruct the full conjugacy histogram at any exponent from the quadratic
and cubic coefficients of the ordered triangle. The arithmetic identification
of the shell difference with the trace at an unramified prime is an input.
-/
noncomputable section
namespace FieldTarget.CylinderThesis.Ellipse
open S3Windows

def power (g : G) : ℕ → G
| 0 => e
| k+1 => mul g (power g k)

theorem period (g : G) (k : ℕ) : power g (k+6) = power g k := by
  induction k with
  | zero =>
    revert g
    simp only [G, Prod.forall]
    decide
  | succ k ih =>
    rw [show k+1+6 = k+6+1 by omega,power,ih,power]

def mirrorAt (k : ℕ) : G := if 2 ∣ k then e else (true,0)
def turnAt (k : ℕ) : G := if 3 ∣ k then e else (false,1)
def baseAt (g : G) (k : ℕ) : G :=
  if paint g = -2 then e else if paint g = 0 then mirrorAt k else turnAt k

theorem period_base (g : G) (k : ℕ) : baseAt g (k+6) = baseAt g k := by
  have h₂ : (2 ∣ k+6) ↔ 2 ∣ k := by omega
  have h₃ : (3 ∣ k+6) ↔ 3 ∣ k := by omega
  simp only [baseAt,mirrorAt,turnAt,h₂,h₃]

theorem six_cases : ∀ k : Fin 6, ∀ g : G,
    parity (power g k.val) = parity (baseAt g k.val) ∧
    paint (power g k.val) = paint (baseAt g k.val) := by
  simp only [G, Prod.forall]
  decide

theorem all_hits (g c : G) (k : ℕ) :
    hits (power g k) c = hits (baseAt g k) c := by
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    by_cases h : k < 6
    · obtain ⟨hp,ht⟩ := six_cases ⟨k,h⟩ g
      rw [powered,powered,hp,ht]
    · have hk : k = (k-6)+6 := by omega
      rw [hk,period,period_base]
      exact ih (k-6) (by omega)

def splitFraction (q n : ℤ) := splitMass q n / 6
def turnFraction (q n : ℤ) := (8/3 * (picture q n 0 2).re - (picture q n 0 3).imJ)/24
def mirrorFraction (q n : ℤ) := 1 - splitFraction q n - turnFraction q n

def readPower (q n : ℤ) (k : ℕ) (c : G) :=
  splitFraction q n * (hits e c:ℝ) +
  mirrorFraction q n * (hits (mirrorAt k) c:ℝ) +
  turnFraction q n * (hits (turnAt k) c:ℝ)

theorem paint_values : ∀ g : G, paint g = -2 ∨ paint g = 0 ∨ paint g = 1 := by
  simp only [G, Prod.forall]
  decide

theorem read_all {q n : ℤ} (hq : q ≠ 0) (h : Balance q) (hn : ¬q ∣ n)
    (g c : G) (hd : diff n = -2 * paint g) (k : ℕ) :
    readPower q n k c = (hits (power g k) c:ℝ) := by
  obtain ⟨h1,h2⟩ := measure hq h hn
  rw [all_hits,readPower,mirrorFraction,splitFraction,turnFraction,splitMass,h1,h2]
  rcases paint_values g with he|he|he <;> norm_num [baseAt,d,hd,he]

theorem read_identity {q n : ℤ} (hq : q ≠ 0) (h : Balance q) (hn : ¬q ∣ n)
    (g : G) (hd : diff n = -2 * paint g) (k : ℕ) :
    readPower q n k e = if power g k = e then 6 else 0 := by
  rw [read_all hq h hn g e hd,powered]
  have ht : 1 + parity (power g k) * parity e + paint (power g k) * paint e =
      if power g k = e then 6 else 0 := by
    rw [← S3Windows.selector]
    change 1 + parity (power g k) * 1 + paint (power g k) * (-2) = _
    ring
  rw [ht]
  split <;> norm_num

theorem weighted_read {ι : Type*} (s : Finset ι) (level axis : ι → ℤ)
    (g c : ι → G) (k : ι → ℕ) (weight : ι → ℝ)
    (hyp : ∀ a ∈ s, axis a ≠ 0 ∧ Balance (axis a) ∧ ¬(axis a ∣ level a) ∧
                     diff (level a) = -2 * paint (g a)) :
    ∑ a ∈ s, weight a * readPower (axis a) (level a) (k a) (c a) =
    ∑ a ∈ s, weight a * (hits (power (g a) (k a)) (c a):ℝ) := by
  refine Finset.sum_congr rfl ?_
  intro a ha
  obtain ⟨h₀,h₁,h₂,h₃⟩ := hyp a ha
  rw [read_all h₀ h₁ h₂ (g a) (c a) h₃]

#print axioms period
#print axioms all_hits
#print axioms read_all
#print axioms read_identity
#print axioms weighted_read
end FieldTarget.CylinderThesis.Ellipse
