import HelixFloor

/-! Equality holds exactly when every prime divisor is 2 modulo 3 and
occurs once. This condition is independent of the dimension. -/
noncomputable section
namespace FieldTarget.CylinderThesis.Ellipse.Corners.Census
open Finset
variable {N : ℕ}

def thin (n : ℕ) : Prop :=
  ∀ p : ℕ, p.Prime → p ∣ n → p % 3 = 2 ∧ ¬p^2 ∣ n

theorem sharp_iff (d : ℕ) (hN : 0 < N) :
    floorCount (d+1) N = excess (d+1) N ↔ thin N := by
  rw [sharp_base d hN]
  constructor
  · intro h p hp hd
    have he := h p (Nat.mem_divisors.mpr ⟨hd,hN.ne'⟩)
    rw [floorCount,ite_eq_right hp.ne_one,← pow_one p,local_rule hp] at he
    have h2 : p%3 = 2 := by
      unfold localBias at he
      split_ifs at he <;> omega
    refine ⟨h2,fun hd2 => ?_⟩
    have hq := h (p^2) (Nat.mem_divisors.mpr ⟨hd2,hN.ne'⟩)
    have hn : p^2 ≠ 1 := ne_of_gt (one_lt_pow₀ hp.one_lt (by decide : 2 ≠ 0))
    rw [floorCount,ite_eq_right hn,local_rule hp] at hq
    norm_num [localBias,h2] at hq
  · intro h t ht
    have ht0 := Nat.pos_of_mem_divisors ht
    rw [floorCount]
    by_cases ht1 : t = 1
    · subst t
      simp [excess_zero (by decide : 0 < 1),chi]
    rw [ite_eq_right ht1,eq_comm,tie_iff ht0]
    obtain ⟨p,hp,hd⟩ := Nat.exists_prime_and_dvd ht1
    have hdN := (Nat.mem_divisors.mp ht).1
    obtain ⟨hr,hs⟩ := h p hp (dvd_trans hd hdN)
    refine ⟨p,Nat.mem_primeFactors.mpr ⟨hp,hd,ht0.ne'⟩,hr,?_⟩
    have hl := hp.factorization_pos_of_dvd ht0.ne' hd
    have hu : ¬2 ≤ t.factorization p :=
      fun hk => hs (dvd_trans ((hp.pow_dvd_iff_le_factorization ht0.ne').mpr hk) hdN)
    rw [show t.factorization p = 1 by omega]
    exact odd_one

theorem shade_minimum {ps : List ℕ} (hi : independent ps) {d : ℕ} (hd : ps.length = d+1)
    (hN : 0 < N) :
    let g := ((shade ps N (0 < ·)).ncard : ℤ) - (shade ps N (· < 0)).ncard
    let b := ∏ p ∈ N.primeFactors, (bin d (N.factorization p) : ℤ)
    b ≤ g ∧ (b = g ↔ thin N) := by
  dsimp only
  rw [excess_read hi hN,hd,← floor_formula d hN]
  exact ⟨excess_bound _ hN,sharp_iff d hN⟩

#print axioms sharp_iff
#print axioms shade_minimum
end FieldTarget.CylinderThesis.Ellipse.Corners.Census
