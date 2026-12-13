import OrbitTogether

/-!
# A common shifted exponent with arbitrarily large multipliers

The multiplier A is fixed before the scheduled label K is specified.
A factor common to every J+50 allows us to read the same auxiliary
exponent at any J in the prefix. An extra factor enforces a prescribed
lower bound for all of the resulting multipliers.
-/
namespace FieldTarget.OrbitMultiples
open OrbitRescale (exponent)

theorem uniform {x : ℝ} (hx : 1/2 < x) (N M : ℕ) :
    ∃ A : ℕ, N+M+12 ≤ A ∧ ∀ K : ℕ,
      (1/2 + 51/(2*(exponent A K : ℝ)+100) < x) ∧
      ∀ J : ℕ, J ≤ N → ∃ B : ℕ, M+12 ≤ B ∧ exponent B J = exponent A K := by
  obtain ⟨C,hC,hcut⟩ := OrbitRescale.common hx
  obtain ⟨D,hD,hdiv⟩ := OrbitTogether.multiple (N+M+10)
  have hC' : 0 < C := by omega
  have hD' : 0 < D := by omega
  have hM : 0 < M+12 := by omega
  refine ⟨C*(D*(M+12)),?_,fun K => ⟨?_,?_⟩⟩
  · exact (show N+M+12 ≤ D by omega).trans
      ((Nat.le_mul_of_pos_right D hM).trans (Nat.le_mul_of_pos_left _ hC'))
  · obtain ⟨L,hL⟩ := OrbitTogether.reindex (A := C) (Nat.mul_pos hD' hM) K
    rw [← hL]
    exact hcut L
  · intro J hj
    obtain ⟨d,hd⟩ := hdiv J (by omega)
    have hd' : 0 < d := Nat.pos_of_ne_zero (fun h => hD'.ne' (by rw [hd,h,mul_zero]))
    refine ⟨(M+12)*(C*d*(K+50)),Nat.le_mul_of_pos_right _ (by positivity),?_⟩
    unfold exponent
    rw [hd]
    congr 1
    ring

theorem scales {x : ℝ} (hx : 1/2 < x) (schedule : ℕ → ℕ) (N : ℕ) :
    ∃ A : ℕ, N+12 ≤ A ∧
      (1/2 + 51/(2*(exponent A (schedule A) : ℝ)+100) < x) ∧
      ∀ J : ℕ, J ≤ N → ∃ B : ℕ, 12 ≤ B ∧ exponent B J = exponent A (schedule A) := by
  obtain ⟨A,ha,h⟩ := uniform hx N 0
  exact ⟨A,ha,h (schedule A)⟩

end FieldTarget.OrbitMultiples

#print axioms FieldTarget.OrbitMultiples.uniform
#print axioms FieldTarget.OrbitMultiples.scales
