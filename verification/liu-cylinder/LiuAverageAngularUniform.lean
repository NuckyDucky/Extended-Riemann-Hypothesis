import LiuAverageAngularRows
import Mathlib.Data.Nat.Sqrt
import Mathlib.Data.Nat.Log

/-! Two averaging steps give a uniform comparison error, independent
of band size. The signed sum itself is retained on the right. -/
noncomputable section
namespace FieldTarget.LiuAverage.Angular
open Finset Real
open scoped Classical

def bandLength (X : ℕ) := X * (X.sqrt + 1)

theorem band_short {X : ℕ} (hx : 64 ≤ X) : 6 * bandLength X < X^2 := by
  have h : 8 ≤ X.sqrt := Nat.le_sqrt'.mpr hx
  have h' : 6*(X.sqrt+1) < X := by nlinarith [Nat.sqrt_le' X]
  rw [bandLength, mul_left_comm, pow_two]
  exact Nat.mul_lt_mul_of_pos_left h' (by omega)

theorem band_error {X B : ℕ} (hx : 0 < X) (hb : X ≤ 2^B) :
    (2 * (2 * (X:ℝ) / bandLength X)^2 + 1/2^B + 1/(X:ℝ)) * (X * log 4) ≤
    10 * log 4 := by
  have hs : (X:ℝ) ≤ ((X.sqrt:ℝ)+1)^2 := by exact_mod_cast (Nat.lt_succ_sqrt' X).le
  have ht : (0:ℝ) < X := by exact_mod_cast hx
  have hd : (1:ℝ)/2^B ≤ 1/X :=
    one_div_le_one_div_of_le ht (by exact_mod_cast hb)
  have hr : (2*(X:ℝ)/bandLength X)^2 ≤ 4/X := by
    rw [bandLength,Nat.cast_mul,Nat.cast_add,Nat.cast_one,div_pow]
    field_simp
    linarith
  rw [← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ (Real.log_nonneg (by norm_num))
  rw [← le_div_iff₀ ht]
  exact (add_le_add (add_le_add (mul_le_mul_of_nonneg_left hr (by norm_num : (0:ℝ) ≤ 2)) hd)
    (le_refl (1/(X:ℝ)))).trans (by apply le_of_eq; ring)

theorem averaged_uniform {X n B : ℕ} {P : Finset Nat.Primes} (hc : Covers X P)
    (z : Nat.Primes → Point) (hz : ∀ p ∈ P, z p ∈ annulus X ∧ N (z p) = p.val)
    (hx : 64 ≤ X) (hn : n ≤ bandLength X) (hb : X ≤ 2^B) :
    |2 * avg (bandLength X) (fun m => signedLog B X m.centralBinom) 2 n -
      ∑ p ∈ P, log p.val * cosine (z p)| ≤ 10 * log 4 := by
  have hx' : 0 < X := by omega
  have hl : 0 < bandLength X := by unfold bandLength; positivity
  refine (averaged hc z hz B hx' hl ?_).trans (band_error hx' hb)
  intro p hp
  have hp' := ((covers_iff X P).mp hc p |>.mp hp).1
  exact ⟨by omega, lt_trans (by have := band_short hx; omega : 2*(n+2*bandLength X)<X^2)
    (by gcongr)⟩

theorem band_exists (X : ℕ) :
    ∃ (P : Finset Nat.Primes) (z : Nat.Primes → Point),
      Covers X P ∧ ∀ p ∈ P, z p ∈ annulus X ∧ N (z p) = p.val := by
  let A := {p : Nat.Primes | ∃ z ∈ annulus X, N z = p.val}
  have ha : A.Finite := by
    refine Set.Finite.of_finite_image (f:=fun p : Nat.Primes => p.val) ?_
      (fun _ _ _ _ h => Subtype.ext h)
    apply ((annulus X).finite_toSet.image N).subset
    rintro _ ⟨p,⟨z,hz,he⟩,rfl⟩
    exact ⟨z,hz,he⟩
  have hc : Covers X ha.toFinset := fun p => ha.mem_toFinset
  have hz : ∀ p : Nat.Primes, ∃ z : Point,
      p ∈ ha.toFinset → z ∈ annulus X ∧ N z = p.val := by
    intro p
    by_cases h : p ∈ ha.toFinset
    · obtain ⟨z,hz,he⟩ := (hc p).mp h
      exact ⟨z,fun _ => ⟨hz,he⟩⟩
    · exact ⟨(0,0),fun h' => (h h').elim⟩
  choose z hz using hz
  exact ⟨ha.toFinset,z,hc,hz⟩

theorem all_bands {X : ℕ} (hx : 64 ≤ X) :
    ∃ (P : Finset Nat.Primes) (z : Nat.Primes → Point),
      (∀ p : Nat.Primes, p ∈ P ↔ X < p.val ∧ p.val ≤ 2*X ∧ p.val % 4 ≠ 3) ∧
      (∀ p ∈ P, z p ∈ annulus X ∧ N (z p) = p.val) ∧
      ∀ n ≤ bandLength X,
        |2 * avg (bandLength X) (fun m => signedLog (Nat.clog 2 X) X m.centralBinom) 2 n -
          ∑ p ∈ P, log p.val * cosine (z p)| ≤ 10 * log 4 := by
  obtain ⟨P,z,hc,hz⟩ := band_exists X
  exact ⟨P,z,(covers_iff X P).mp hc,hz,fun n hn =>
    averaged_uniform hc z hz hx hn (Nat.le_pow_clog (by decide) X)⟩

end FieldTarget.LiuAverage.Angular
end

#print axioms FieldTarget.LiuAverage.Angular.averaged_uniform
#print axioms FieldTarget.LiuAverage.Angular.all_bands
