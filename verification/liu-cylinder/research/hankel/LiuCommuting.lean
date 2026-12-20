import LiuIntegralRow

/-!
A single fixed step controls all the increments of a centered profile.
For a fixed jump it suffices to know the normalized error dies at infinity.
In particular, an a priori bound may depend arbitrarily on the jump.
No zero-location or prime-distribution hypothesis is used here.
-/
noncomputable section
namespace FieldTarget.CylinderThesis.TurnPulse.Smooth
open Real Filter Topology

def jump (S : ℝ → ℝ) (h t : ℝ) := exp (t/2) * (S (t+h) - S t)

theorem commute (S : ℝ → ℝ) (b h t : ℝ) :
    jump S h t - exp (-b/2) * jump S h (t+b) =
      jump S b t - exp (-h/2) * jump S b (t+h) := by
  unfold jump
  rw [← mul_assoc, ← mul_assoc (exp (-h/2)), ← Real.exp_add, ← Real.exp_add,
    show -b/2 + (t+b)/2 = t/2 by ring,
    show -h/2 + (t+h)/2 = t/2 by ring,
    show t+b+h = t+h+b by ring]
  ring

theorem steps {f : ℕ → ℝ} {u R : ℝ} (hu : 0 ≤ u)
    (h : ∀ n, |f n| ≤ R * (1-u) + u * |f (n+1)|) (n : ℕ) :
    |f 0| ≤ R + u^n * (|f n|-R) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h' := mul_le_mul_of_nonneg_left (h n) (pow_nonneg hu n)
    rw [pow_succ]
    linarith only [ih, h']

theorem single_bound {S : ℝ → ℝ} {b h B t : ℝ} (hb : 0 < b) (hh : 0 ≤ h)
    (hB : ∀ x, |jump S b x| ≤ B)
    (tail : Tendsto (fun n : ℕ => exp (-b/2)^n * |jump S h (t+n*b)|)
      atTop (𝓝 0)) :
    |jump S h t| ≤ 2*B/(1-exp (-b/2)) := by
  let u := exp (-b/2)
  let R := 2*B/(1-u)
  let f : ℕ → ℝ := fun n => jump S h (t+n*b)
  have hu : 0 ≤ u := (exp_pos _).le
  have hu' : u < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have hR : R * (1-u) = 2*B := div_mul_cancel₀ _ (sub_pos.mpr hu').ne'
  have hx (x : ℝ) : |jump S h x| ≤ R * (1-u) + u * |jump S h (x+b)| := by
    have ht := commute S b h x
    have hw : |exp (-h/2) * jump S b (x+h)| ≤ B := by
      rw [abs_mul, abs_of_pos (exp_pos _)]
      exact (mul_le_of_le_one_left (abs_nonneg _)
        (Real.exp_le_one_iff.mpr (by linarith))).trans (hB _)
    have hz := (abs_sub (jump S b x) (exp (-h/2) * jump S b (x+h))).trans
      (add_le_add (hB _) hw)
    rw [← ht] at hz
    have hv := abs_sub_abs_le_abs_sub (jump S h x) (exp (-b/2) * jump S h (x+b))
    rw [abs_mul, abs_of_pos (exp_pos _)] at hv
    rw [hR]
    change _ ≤ 2*B + exp (-b/2) * _
    linarith only [hv,hz]
  have hf (n : ℕ) : |f n| ≤ R * (1-u) + u * |f (n+1)| := by
    unfold f
    rw [Nat.cast_add,Nat.cast_one, add_mul,one_mul,← add_assoc]
    exact hx _
  have hp := tendsto_pow_atTop_nhds_zero_of_lt_one hu hu'
  have hs : Tendsto (fun n : ℕ => R + (u^n * |f n| - u^n * R)) atTop (𝓝 R) := by
    simpa using (tendsto_const_nhds (x := R)).add (tail.sub (hp.mul_const R))
  have hv : |f 0| ≤ R := by
    apply le_of_tendsto_of_tendsto tendsto_const_nhds hs
    exact Eventually.of_forall fun n => by
      dsimp
      rw [← mul_sub]
      exact steps hu hf n
  simpa [f] using hv

theorem uniform_bound {S : ℝ → ℝ} {b h B : ℝ} (hb : 0 < b) (hh : 0 ≤ h)
    (hB : ∀ t, |jump S b t| ≤ B)
    (prior : ∃ C, ∀ t, |jump S h t| ≤ C) (t : ℝ) :
    |jump S h t| ≤ 2*B/(1-exp (-b/2)) := by
  obtain ⟨C,hC⟩ := prior
  refine single_bound hb hh hB ?_
  have hp := tendsto_pow_atTop_nhds_zero_of_lt_one (exp_pos (-b/2)).le
    (Real.exp_lt_one_iff.mpr (by linarith))
  exact squeeze_zero (fun n => by positivity)
    (fun n => mul_le_mul_of_nonneg_left (hC _) (pow_nonneg (exp_pos _).le n))
    (by simpa using hp.mul_const C)

#print axioms commute
#print axioms single_bound
#print axioms uniform_bound
end FieldTarget.CylinderThesis.TurnPulse.Smooth
