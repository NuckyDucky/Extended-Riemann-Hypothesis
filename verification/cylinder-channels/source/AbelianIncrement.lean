import DirichletSharp
import ChannelAbel

namespace CylinderBand.Twelve

open AlpogeSuperZeta Real Set
open scoped Classical
noncomputable section

def strictCutArgument (closed : Bool) (y : ℝ) : ℝ :=
  if closed then (⌊exp y⌋₊ : ℝ) + 1 else exp y

theorem strictCutArgument_bounds (closed : Bool) (y : ℝ) :
    exp y ≤ strictCutArgument closed y ∧ strictCutArgument closed y ≤ exp y + 1 := by
  cases closed
  · simp [strictCutArgument]
  · simpa [strictCutArgument] using
      And.intro (Nat.lt_floor_add_one (exp y)).le
        (add_le_add_left (Nat.floor_le (exp_nonneg y)) (1:ℝ))

theorem strictCutArgument_lt_iff (closed : Bool) (y : ℝ) {p : ℕ} (hp : p.Prime) :
    (p : ℝ) < strictCutArgument closed y ↔ if closed then log (p : ℝ) ≤ y else log (p : ℝ) < y := by
  have hpos : (0 : ℝ) < p := Nat.cast_pos.mpr hp.pos
  cases closed
  · simpa [strictCutArgument] using (log_lt_iff_lt_exp hpos).symm
  · simp only [strictCutArgument, ite_true]
    rw [log_le_iff_le_exp hpos, ← Nat.le_floor_iff (exp_nonneg y)]
    rw [← Nat.cast_one, ← Nat.cast_add, Nat.cast_lt]
    exact Nat.lt_succ_iff

theorem residue276_omitted_zero (χ : DirichletCharacter ℂ 276) {p : ℕ}
    (h : p = 2 ∨ p = 3 ∨ p = 23) : χ (p : ZMod 276) = 0 := by
  rcases h with rfl | rfl | rfl <;>
    exact χ.map_nonunit (by rw [ZMod.isUnit_iff_coprime]; decide)

theorem sample_cut_strictPrefix (χ : DirichletCharacter ℂ 276) (e : ℝ) (v : ℕ → ℝ)
    (hv : ∀ N p, p ∈ sample N → ((e*v p : ℝ) : ℂ) = χ (p : ZMod 276) * (Real.log p : ℂ))
    {T y : ℝ} (hyT : y ≤ 2*T) (s : Bool) :
    ((e * (∑ p ∈ Order.cut (sample (cutoff T)) s y, v p) : ℝ) : ℂ) =
      Mellin.strictPrimePrefix χ (strictCutArgument s y) := by
  let Q := Order.cut (sample (cutoff T)) s y
  let R := (Finset.range ⌈strictCutArgument s y⌉₊).filter Nat.Prime
  have hsub : Q ⊆ R := by
    intro p hp
    have hm := Finset.mem_filter.mp hp
    have hprime := (Finset.mem_filter.mp hm.1).2.1
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_ceil.mpr
      ((strictCutArgument_lt_iff s y hprime).mpr hm.2)), hprime⟩
  have hzero (p : ℕ) (hp : p ∈ R) (hn : p ∉ Q) :
      χ (p : ZMod 276) * (Real.log p : ℂ) = 0 := by
    have hprime := (Finset.mem_filter.mp hp).2
    have hctrl := (strictCutArgument_lt_iff s y hprime).mp
      (Nat.lt_ceil.mp (Finset.mem_range.mp (Finset.mem_filter.mp hp).1))
    have hlog : log (p : ℝ) ≤ y := by
      cases s
      · exact (show log (p : ℝ) < y from hctrl).le
      · exact hctrl
    have hpl : p ≤ cutoff T := Nat.le_floor ((log_le_iff_le_exp (Nat.cast_pos.mpr hprime.pos)).mp
      (hlog.trans hyT))
    by_cases hs : p = 2 ∨ p = 3 ∨ p = 23
    · rw [residue276_omitted_zero χ hs, zero_mul]
    · have h₂ : ¬ 2 ∣ p := fun h => hs (Or.inl
        ((Nat.prime_dvd_prime_iff_eq (by decide : Nat.Prime 2) hprime).mp h).symm)
      have h₃ : ¬ 3 ∣ p := fun h => hs (Or.inr (Or.inl
        ((Nat.prime_dvd_prime_iff_eq (by decide : Nat.Prime 3) hprime).mp h).symm))
      have h23 : p ≠ 23 := fun h => hs (Or.inr (Or.inr h))
      have hu : FieldTarget.PrimePairs.ClassReadout.unit12 p := by
        unfold FieldTarget.PrimePairs.ClassReadout.unit12
        omega
      exact (hn (Finset.mem_filter.mpr
        ⟨Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hprime.pos,hpl⟩,hprime,h23,hu⟩,hctrl⟩)).elim
  calc
    _ = ∑ p ∈ Q, ((e*v p : ℝ) : ℂ) := by
      rw [Finset.mul_sum, Complex.ofReal_sum]
    _ = ∑ p ∈ Q, χ (p : ZMod 276) * (Real.log p : ℂ) := by
      exact Finset.sum_congr rfl fun p hp => hv (cutoff T) p (Finset.mem_filter.mp hp).1
    _ = _ := Finset.sum_subset hsub hzero

theorem dirichlet_cut_main_term (hDir : DirichletLZerosOnLine)
    (χ : DirichletCharacter ℂ 276) (e : ℝ) (he : |e| = 1) (he₁ : χ = 1 → e = 1)
    (v : ℕ → ℝ)
    (hv : ∀ N p, p ∈ sample N → ((e*v p : ℝ) : ℂ) = χ (p : ZMod 276) * (Real.log p : ℂ))
    {α : ℝ} (hα : 1/2 < α) (hα₁ : α < 1) :
    ∃ K ≥ 0, ∀ {T y : ℝ}, 1 ≤ y → y ≤ 2*T → ∀ s : Bool,
      |(∑ p ∈ Order.cut (sample (cutoff T)) s y, v p) -
        (if χ = 1 then (1:ℝ) else 0)*exp y| ≤ K*exp (α*y) := by
  obtain ⟨C, hC, hP⟩ := Mellin.dirichlet_prime_prefix_main_term hDir χ hα hα₁
  refine ⟨2*C+1, by positivity, fun {T y} hy hyT s => ?_⟩
  let X := strictCutArgument s y
  let F := ∑ p ∈ Order.cut (sample (cutoff T)) s y, v p
  let d : ℝ := if χ = 1 then 1 else 0
  have hd : |d| ≤ 1 := by
    dsimp only [d]
    split <;> norm_num
  have hed : e*d = d := by
    dsimp only [d]
    split
    · rw [he₁ ‹χ = 1›]
      simp
    · simp
  obtain ⟨hlo, hhi⟩ := strictCutArgument_bounds s y
  have hX : 2 ≤ X := (exp_one_gt_two.le.trans (exp_le_exp.mpr hy)).trans hlo
  have hnorm : |e*F - d*X| ≤ C*X^α := by
    have h := hP X hX
    have hEq := sample_cut_strictPrefix χ e v hv hyT s
    change (↑(e*F) : ℂ) = Mellin.strictPrimePrefix χ X at hEq
    unfold Mellin.strictPrimePrefix at hEq
    rw [← hEq] at h
    by_cases hc : χ = 1
    · rw [ite_eq_left hc, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs] at h
      simpa only [show d = 1 by simp [d,hc], one_mul] using h
    · rw [ite_eq_right hc, ← Complex.ofReal_zero, ← Complex.ofReal_sub,
        Complex.norm_real, Real.norm_eq_abs] at h
      simpa only [show d = 0 by simp [d,hc], zero_mul] using h
  have hFX : |F - d*X| ≤ C*X^α := by
    have hEq : e*(F-d*X) = e*F-d*X := by rw [mul_sub, ← mul_assoc, hed]
    rwa [← hEq, abs_mul, he, one_mul] at hnorm
  have hα₀ : 0 ≤ α := by linarith only [hα]
  have hexp : 1 ≤ exp y := one_le_exp (by linarith only [hy])
  have hxpow : X^α ≤ 2*exp (α*y) := by
    have hX₂ : X ≤ 2*exp y := by dsimp only [X]; linarith only [hhi, hexp]
    have h2pow : (2:ℝ)^α ≤ 2 := by
      simpa only [Real.rpow_one] using
        Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 2) hα₁.le
    calc
      _ ≤ (2*exp y)^α := Real.rpow_le_rpow (by linarith only [hX]) hX₂ hα₀
      _ = (2:ℝ)^α * exp (α*y) := by
        rw [Real.mul_rpow (by norm_num) (exp_nonneg _), Real.rpow_def_of_pos (exp_pos _), log_exp,
          mul_comm y α]
      _ ≤ _ := mul_le_mul_of_nonneg_right h2pow (exp_nonneg _)
  have harg : |d*(X-exp y)| ≤ 1 := by
    have hh : 0 ≤ X-exp y := sub_nonneg.mpr hlo
    rw [abs_mul, abs_of_nonneg hh]
    calc
      _ ≤ 1*(X-exp y) := mul_le_mul_of_nonneg_right hd hh
      _ ≤ 1 := by dsimp only [X]; linarith only [hhi]
  have hE : 1 ≤ exp (α*y) := one_le_exp (mul_nonneg hα₀ (by linarith only [hy]))
  change |F-d*exp y| ≤ _
  rw [show F-d*exp y = (F-d*X) + d*(X-exp y) by ring]
  calc
    _ ≤ |F-d*X| + |d*(X-exp y)| := abs_add_le _ _
    _ ≤ C*X^α + 1 := add_le_add hFX harg
    _ ≤ _ := by linarith only [mul_le_mul_of_nonneg_left hxpow hC, hE,
      show (2*C+1)*exp (α*y) = C*(2*exp (α*y)) + exp (α*y) by ring]

/-- The ordinary Dirichlet prefix estimates transfer to the actual weighted cuts. -/
theorem dirichlet_weighted_increment (hDir : DirichletLZerosOnLine)
    (χ : DirichletCharacter ℂ 276) (e : ℝ) (he : |e| = 1) (he₁ : χ = 1 → e = 1)
    (v : ℕ → ℝ)
    (hv : ∀ N p, p ∈ sample N → ((e*v p : ℝ) : ℂ) = χ (p : ZMod 276) * (Real.log p : ℂ))
    {ε : ℝ} (hε : 0 < ε) (hε₁ : ε < 1/2) :
    ∃ C ≥ 0, ∀ {T b x : ℝ}, 1 ≤ x → x ≤ b → b ≤ 2*T → ∀ s : Bool,
      |Order.ChannelAbel.increment (sample (cutoff T)) (fun p => Order.ChannelAbel.weight p*v p)
        s x b - (if χ = 1 then (1:ℝ) else 0)*(b-x)| ≤ C*exp ((1/2+ε)*b-x) := by
  let α := 1/2+ε
  have hα : 1/2 < α := by dsimp only [α]; linarith only [hε]
  have hα₁ : α < 1 := by dsimp only [α]; linarith only [hε₁]
  have hα₀ : 0 ≤ α := by linarith only [hα]
  obtain ⟨K, hK, hP⟩ := dirichlet_cut_main_term hDir χ e he he₁ v hv hα hα₁
  refine ⟨2*K+1, by positivity, fun {T b x} hx hxb hbT s => ?_⟩
  let d : ℝ := if χ = 1 then 1 else 0
  let D := 2*K*exp (α*b)
  have hd : |d| ≤ 1 := by dsimp only [d]; split <;> norm_num
  have hD : 0 ≤ D := by dsimp only [D]; positivity
  have hA (t : ℝ) (ht : t ∈ Icc x b) :
      |Order.ChannelAbel.increment (sample (cutoff T)) v s x t - d*(exp t-exp x)| ≤ D := by
    let F (u : ℝ) (c : Bool) := ∑ p ∈ Order.cut (sample (cutoff T)) c u, v p
    have hEq : Order.ChannelAbel.increment (sample (cutoff T)) v s x t - d*(exp t-exp x) =
        (F t true-d*exp t) - (F x s-d*exp x) := by unfold Order.ChannelAbel.increment; dsimp [F]; ring
    have h₁ := hP (hx.trans ht.1) (ht.2.trans hbT) true
    have h₂ := hP hx (hxb.trans hbT) s
    have hlarge (u : ℝ) (hu : u ≤ b) : K*exp (α*u) ≤ K*exp (α*b) :=
      mul_le_mul_of_nonneg_left (exp_le_exp.mpr (mul_le_mul_of_nonneg_left hu hα₀)) hK
    rw [hEq]
    calc
      _ ≤ |F t true-d*exp t| + |F x s-d*exp x| := abs_sub _ _
      _ ≤ K*exp (α*t) + K*exp (α*x) := add_le_add h₁ h₂
      _ ≤ D := by dsimp only [D]; linarith only [hlarge t ht.2, hlarge x hxb]
  have hW := Order.ChannelAbel.weighted_transfer (sample (cutoff T)) v s hx hxb hd hD hA
  refine hW.trans ?_
  change (D+1)*exp (-x) ≤ (2*K+1)*exp (α*b-x)
  have hE : 1 ≤ exp (α*b) := one_le_exp (mul_nonneg hα₀ (by linarith only [hx,hxb]))
  rw [sub_eq_add_neg, exp_add, ← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ (exp_nonneg _)
  dsimp only [D]
  linarith only [hE, show (2*K+1)*exp (α*b) = 2*K*exp (α*b) + exp (α*b) by ring]

end
end CylinderBand.Twelve

#print axioms CylinderBand.Twelve.strictCutArgument_bounds
#print axioms CylinderBand.Twelve.strictCutArgument_lt_iff
#print axioms CylinderBand.Twelve.residue276_omitted_zero
#print axioms CylinderBand.Twelve.sample_cut_strictPrefix
#print axioms CylinderBand.Twelve.dirichlet_cut_main_term
#print axioms CylinderBand.Twelve.dirichlet_weighted_increment
