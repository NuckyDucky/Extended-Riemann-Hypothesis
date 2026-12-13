import AbelianRows
import DirichletEnergy
import Mathlib.NumberTheory.DirichletCharacter.Orthogonality

namespace CylinderBand.ResiduePrime
open Finset
open scoped Classical
noncomputable section
variable {N : ℕ} [NeZero N]

private def shellWidth (m : ℕ) : ℝ := (m - m/2 : ℕ)
private def characterShell (χ : DirichletCharacter ℂ N) (m : ℕ) : ℂ :=
  ∑ p ∈ FieldTarget.PrimePairs.shell m, χ (p : ZMod N) * (Real.log p : ℂ)

private def primePrefix (χ : DirichletCharacter ℂ N) (n : ℕ) : ℂ :=
  ∑ p ∈ (Finset.range n).filter Nat.Prime, χ (p : ZMod N) * (Real.log p : ℂ)

omit [NeZero N] in
private theorem characterShell_eq_sub (χ : DirichletCharacter ℂ N) (m : ℕ) :
    characterShell χ m = primePrefix χ (m+1) - primePrefix χ (m/2+1) := by
  let U := (Finset.range (m+1)).filter Nat.Prime
  let L := (Finset.range (m/2+1)).filter Nat.Prime
  have hLU : L ⊆ U := by
    intro p hp
    obtain ⟨h, hprime⟩ := Finset.mem_filter.mp hp
    refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ?_, hprime⟩
    have ht := Finset.mem_range.mp h
    have hm := Nat.div_le_self m 2
    omega
  have hset : FieldTarget.PrimePairs.shell m = U \ L := by
    ext p
    by_cases hp : p.Prime <;>
      simp only [hp, and_false, and_true, not_false_eq_true, FieldTarget.PrimePairs.shell, DyadicPrimeWindow.cellIndices, U, L,
      Finset.mem_filter, Finset.mem_range, Finset.mem_sdiff]
    omega
  unfold characterShell primePrefix
  rw [hset, Finset.sum_sdiff_eq_sub hLU]


private theorem characterShell_bound (χ : DirichletCharacter ℂ N) {σ : ℝ}
    (hσ : 1/2 < σ) (hσ₁ : σ < 1) :
    ∃ C ≥ 0, ∀ m : ℕ, 2 ≤ m →
      ‖characterShell χ m - (if χ = 1 then (shellWidth m : ℂ) else 0)‖ ≤ C*(m:ℝ)^σ := by
  obtain ⟨C,hC,hpre⟩ := Mellin.dirichlet_prime_prefix_unconditional χ hσ hσ₁
  refine ⟨2*C*(2:ℝ)^σ, by positivity, fun m hm => ?_⟩
  let u : ℕ := m+1
  let l : ℕ := m/2+1
  let term (n : ℕ) : ℂ := if χ = 1 then (n : ℂ) else 0
  have hpre' (n : ℕ) (hn : 2 ≤ n) : ‖primePrefix χ n - term n‖ ≤ C*(n:ℝ)^σ := by
    have hre : (2:ℝ) ≤ n := by exact_mod_cast hn
    simpa only [primePrefix, term, Nat.ceil_natCast, Complex.ofReal_natCast] using hpre n hre
  have hu : 2 ≤ u := by dsimp [u]; omega
  have hl : 2 ≤ l := by dsimp [l]; omega
  have hU : (u:ℝ) ≤ 2*m := by
    have hu' : u ≤ 2*m := by dsimp [u]; omega
    exact_mod_cast hu'
  have hL : (l:ℝ) ≤ 2*m := by
    have hl' : l ≤ 2*m := by dsimp [l]; omega
    exact_mod_cast hl'
  have he : term u-term l = (if χ = 1 then (shellWidth m : ℂ) else 0) := by
    have hm₂ := Nat.div_le_self m 2
    by_cases h : χ = 1
    · simp only [term, ite_eq_left h, u, l, shellWidth, Nat.cast_sub hm₂]
      push_cast
      ring
    · simp only [term, ite_eq_right h, sub_zero]
  rw [characterShell_eq_sub, ← he]
  change ‖(primePrefix χ u-primePrefix χ l) - (term u-term l)‖ ≤ _
  rw [show (primePrefix χ u-primePrefix χ l) - (term u-term l) =
    (primePrefix χ u-term u)-(primePrefix χ l-term l) by ring]
  have hσ₀ : 0 ≤ σ := by linarith
  calc
    _ ≤ ‖primePrefix χ u-term u‖ + ‖primePrefix χ l-term l‖ := norm_sub_le _ _
    _ ≤ C*(u:ℝ)^σ + C*(l:ℝ)^σ := add_le_add (hpre' _ hu) (hpre' _ hl)
    _ ≤ C*(2*m:ℝ)^σ + C*(2*m:ℝ)^σ := by
      apply add_le_add <;> apply mul_le_mul_of_nonneg_left _ hC
      · exact Real.rpow_le_rpow (Nat.cast_nonneg _) hU hσ₀
      · exact Real.rpow_le_rpow (Nat.cast_nonneg _) hL hσ₀
    _ = _ := by rw [Real.mul_rpow (by norm_num) (Nat.cast_nonneg m)]; ring

private def weight (S : Finset (ZMod N)ˣ) (χ : DirichletCharacter ℂ N) : ℂ :=
  (∑ u ∈ S, χ (u : ZMod N)⁻¹) / S.card

private theorem resolution (S : Finset (ZMod N)ˣ) (d : ℕ) (hd : S.card * d = N.totient)
    (a : ZMod N) :
    (∑ χ : DirichletCharacter ℂ N, weight S χ * χ a) =
      if ∃ u ∈ S, (u : ZMod N) = a then (d : ℂ) else 0 := by
  simp only [weight, div_mul_eq_mul_div, ← Finset.sum_div, Finset.sum_mul]
  rw [Finset.sum_comm]
  simp only [DirichletCharacter.sum_char_inv_mul_char_eq ℂ (Units.isUnit _)]
  split_ifs with h
  · obtain ⟨u,hu,rfl⟩ := h
    rw [Finset.sum_eq_single_of_mem u hu, ite_eq_left rfl, ← hd, Nat.cast_mul]
    · exact mul_div_cancel_left₀ _ (by exact_mod_cast
        (show S.card ≠ 0 from (Finset.card_pos.mpr ⟨u,hu⟩).ne'))
    · intro v _ hv
      exact ite_eq_right (fun e => hv (Units.ext e))
  · rw [Finset.sum_eq_zero, zero_div]
    intro u hu
    exact ite_eq_right (fun e => h ⟨u,hu,e⟩)

omit [NeZero N] in
private theorem weight_one (S : Finset (ZMod N)ˣ) (hs : S.card ≠ 0) : weight S 1 = 1 := by
  simp only [weight, ZMod.inv_coe_unit, MulChar.one_apply_coe, Finset.sum_const,
    nsmul_eq_mul, mul_one]
  exact div_self (by exact_mod_cast hs)

/-- The normalized log mass of any set of unit classes on the dyadic shell. -/
theorem shell_bound (S : Finset (ZMod N)ˣ) (d : ℕ) (hd : S.card * d = N.totient)
    (ε : ℝ) (hε : 0 < ε) (hε' : ε < 1/2) :
    ∃ C ≥ 0, ∃ M : ℕ, ∀ m ≥ M,
      |(d : ℝ) * (∑ p ∈ FieldTarget.PrimePairs.shell m,
        if ∃ u ∈ S, (u : ZMod N) = (p : ZMod N) then Real.log p else 0) -
          ((m - m/2 : ℕ) : ℝ)| ≤ C*(m:ℝ)^(1/2+ε) := by
  have hs : S.card ≠ 0 := by
    have ht := Nat.totient_pos.mpr (NeZero.pos N)
    intro h
    rw [h, zero_mul] at hd
    omega
  choose C hC hbound using fun χ : DirichletCharacter ℂ N =>
    characterShell_bound χ (show 1/2 < 1/2+ε by linarith) (by linarith)
  refine ⟨∑ χ, ‖weight S χ‖ * C χ, sum_nonneg (fun χ _ => mul_nonneg (norm_nonneg _) (hC χ)),
    2, fun m hm => ?_⟩
  let main (χ : DirichletCharacter ℂ N) : ℂ := if χ = 1 then (shellWidth m : ℂ) else 0
  have hmain : (∑ χ, weight S χ * main χ) = (shellWidth m : ℂ) := by
    simp [main, mul_ite, weight_one S hs]
  have hsum : (∑ χ, weight S χ * characterShell χ m) =
      (((d : ℝ) * (∑ p ∈ FieldTarget.PrimePairs.shell m,
        if ∃ u ∈ S, (u : ZMod N) = (p : ZMod N) then Real.log p else 0) : ℝ) : ℂ) := by
    simp only [characterShell, Complex.ofReal_mul, Complex.ofReal_sum, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun p _ => ?_
    simp only [← mul_assoc, ← Finset.sum_mul, resolution S d hd]
    split_ifs <;> simp
  rw [← Real.norm_eq_abs, ← Complex.norm_real, Complex.ofReal_sub, ← hsum]
  change ‖_ - (shellWidth m : ℂ)‖ ≤ _
  rw [← hmain, ← Finset.sum_sub_distrib, Finset.sum_mul]
  refine (norm_sum_le _ _).trans (sum_le_sum fun χ _ => ?_)
  rw [← mul_sub, norm_mul, mul_assoc]
  exact mul_le_mul_of_nonneg_left (hbound χ m hm) (norm_nonneg _)

end
end CylinderBand.ResiduePrime

#print axioms CylinderBand.ResiduePrime.shell_bound


