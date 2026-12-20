import HelixTracePopulation

/-! Return to the two original starts. Two extra primes reveal both counts. -/
noncomputable section
namespace FieldTarget.CylinderThesis.Ellipse.Corners.Census
open Finset ArithmeticFunction
variable {N d m t : ℕ}


variable {p q n : ℤ}

/-- Compare the first ellipse after a balanced prime with the second after a principal prime. -/
def crossGap (q p n : ℤ) := reps A (q*n) - reps B (p*n)

theorem cross_overlap (hq : Balance q) (hp : Principal p) (n : ℤ) :
    crossGap q p n = ((common p B n).ncard : ℤ) - (common q A n).ncard := by
  unfold crossGap
  have h := (hq n).1
  have g := (hp n).2
  omega

theorem cross_away (hq : Balance q) (hp : Principal p) (hq0 : q ≠ 0) (hp0 : p ≠ 0)
    (hu : ¬q ∣ n) (hv : ¬p ∣ n) : crossGap q p n = 0 := by
  rw [cross_overlap hq hp,(overlap_count q hq0 A (A_scale q) n).2 hu,
    (overlap_count p hp0 B (B_scale p) n).2 hv]
  decide

theorem cross_return (hq : Balance q) (hp : Principal p) (h₁ : Prime q) (h₂ : Prime p)
    (hu : ¬q ∣ p) (hv : ¬p ∣ q) (hn : ¬q ∣ n) (hm : ¬p ∣ n) :
    crossGap q p (q*n) = -reps A n ∧ crossGap q p (p*n) = reps B n := by
  have hq' : ¬q ∣ p*n := fun h => hn ((h₁.dvd_or_dvd h).resolve_left hu)
  have hp' : ¬p ∣ q*n := fun h => hm ((h₂.dvd_or_dvd h).resolve_left hv)
  constructor
  · rw [cross_overlap hq hp,(overlap_count q h₁.ne_zero A (A_scale q) n).1,
      (overlap_count p h₂.ne_zero B (B_scale p) _).2 hp']
    simp
  · rw [cross_overlap hq hp,(overlap_count p h₂.ne_zero B (B_scale p) n).1,
      (overlap_count q h₁.ne_zero A (A_scale q) _).2 hq']
    simp

/-- The two probes cannot both miss a nonzero height. -/
theorem cross_height (hq : Balance q) (hp : Principal p) (h₁ : Prime q) (h₂ : Prime p)
    (hu : ¬q ∣ p) (hv : ¬p ∣ q) (hn : ¬q ∣ n) (hm : ¬p ∣ n) :
    2 * crossGap q p (p*n) - crossGap q p (q*n) = mass n := by
  obtain ⟨a,b⟩ := cross_return hq hp h₁ h₂ hu hv hn hm
  rw [a,b,mass]
  ring

theorem at13 : Balance 13 := by
  have h : Prime (13:ℤ) := Nat.prime_iff_prime_int.mp (by decide : Nat.Prime 13)
  exact other_balance (x:=2) (y:=1) h (by decide) (by decide) (by decide)

theorem blind_walk {ps : List ℕ} (ha : ¬13 ∣ ps.prod) (hb : ¬59 ∣ ps.prod)
    (hu : ¬13 ∣ n) (hv : ¬59 ∣ n) (j : Fin ps.length → ℕ) :
    (observe ps (13*n) j).1 = (observe ps (59*n) j).2 := by
  have p : Prime (13:ℤ) := Nat.prime_iff_prime_int.mp (by decide : Nat.Prime 13)
  have r : Prime (59:ℤ) := Nat.prime_iff_prime_int.mp (by decide : Nat.Prime 59)
  have a : ¬ (13:ℤ) ∣ scale ps j*n := fun h =>
    (no_factor (by decide : Nat.Prime 13) ha j) ((p.dvd_or_dvd h).resolve_right hu)
  have b : ¬ (59:ℤ) ∣ scale ps j*n := fun h =>
    (no_factor (by decide : Nat.Prime 59) hb j) ((r.dvd_or_dvd h).resolve_right hv)
  change reps A (scale ps j * (13*n)) = reps B (scale ps j * (59*n))
  rw [mul_left_comm _ 13,mul_left_comm _ 59]
  exact sub_eq_zero.mp (cross_away at13 principal59 p.ne_zero r.ne_zero a b)

theorem blind_crossing :
    (∀ j, (observe [2,3,29] 468 j).1 = (observe [2,3,29] 2124 j).2) ∧
    crossGap 13 59 (13*36) = -6 ∧ crossGap 13 59 (59*36) = 6 := by
  refine ⟨blind_walk (n:=36) (ps:=[2,3,29]) (by decide) (by decide)
    (by decide) (by decide),?_⟩
  have h := cross_return (n:=36) at13 principal59
    (Nat.prime_iff_prime_int.mp (by decide : Nat.Prime 13))
    (Nat.prime_iff_prime_int.mp (by decide : Nat.Prime 59))
    (by decide) (by decide) (by decide) (by decide)
  have a : reps A 36 = 6 := by
    rw [Crossing.boardA (by decide : (36:ℤ) ≤ 59)]
    decide +kernel
  have b : reps B 36 = 6 := by
    rw [Crossing.boardB (by decide : (36:ℤ) ≤ 59)]
    decide +kernel
  rwa [a,b] at h

#print axioms cross_overlap
#print axioms cross_away
#print axioms cross_return
#print axioms cross_height
#print axioms at13
#print axioms blind_walk
#print axioms blind_crossing
end FieldTarget.CylinderThesis.Ellipse.Corners.Census
