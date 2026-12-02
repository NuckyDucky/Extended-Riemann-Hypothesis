import QuarticOrderedTurns
import SuperZeta.MellinContinuation
import SuperZeta.CapRecovery.Resonant
import Mathlib.Topology.Order.IntermediateValue

namespace SuperZeta.NegativeIntegerPaint

noncomputable section

open Complex QuarticOrderedTurns
open scoped ComplexConjugate

/-- The archive's unit-coupling Mellin correction occupies the first slot. -/
def tagged (s b : ℂ) : Quaternion ℝ := pack (Reference.entireCorrection 1 s) b

def readMark (q : Quaternion ℝ) : ℂ := ⟨q.imJ, q.imK⟩

/-- Each individual order retains the mark when the scalar slot vanishes. -/
def readTurnedMark (q : Quaternion ℝ) : ℂ := -I * conj (readMark q)

theorem negative_integer_values (n : ℕ) :
    Reference.entireCorrection 1 (-(n + 1 : ℂ)) = 0 ∧
      riemannZeta (2 * (-(n + 1 : ℂ))) = 0 ∧
      UnitSpectrum.continuation (-(n + 1 : ℂ)) = 0 := by
  have hJ : Reference.entireCorrection 1 (-(n + 1 : ℂ)) = 0 := by
    simpa using Reference.entireCorrection_neg_nat (q := 1) (by norm_num) (n + 1)
  have hz : riemannZeta (2 * (-(n + 1 : ℂ))) = 0 := by
    rw [show 2 * (-(n + 1 : ℂ)) = -2 * (n + 1) by ring]
    exact riemannZeta_neg_two_mul_nat_add_one n
  exact ⟨hJ, hz, by rw [UnitSpectrum.continuation, hJ, hz, mul_zero, add_zero]⟩

theorem unit_value : Reference.entireCorrection 1 1 = 1 := by
  simpa using Reference.entireCorrection_one (q := 1) (by norm_num)

theorem tagged_negative_integer (n : ℕ) (b : ℂ) :
    readMark (tagged (-(n + 1 : ℂ)) b) = b ∧
      readTurnedMark (jk (tagged (-(n + 1 : ℂ)) b)) = b ∧
      readTurnedMark (kj (tagged (-(n + 1 : ℂ)) b)) = b ∧
      jk (tagged (-(n + 1 : ℂ)) b) - kj (tagged (-(n + 1 : ℂ)) b) = 0 := by
  rw [tagged, (negative_integer_values n).1]
  obtain ⟨hj, hk⟩ := zero_orders b
  have h : readTurnedMark (pack 0 (-I * conj b)) = b := by
    change -I * conj (-I * conj b) = b
    simp [map_mul, ← mul_assoc, I_mul_I]
  exact ⟨rfl, hj ▸ h, hk ▸ h, by rw [hj, hk, sub_self]⟩

/-- With the same supplied mark, the vanished first slot cannot distinguish
two different negative integer inputs. -/
theorem negative_integers_same_tag (m n : ℕ) (b : ℂ) :
    tagged (-(m + 1 : ℂ)) b = tagged (-(n + 1 : ℂ)) b := by
  simp only [tagged, (negative_integer_values m).1, (negative_integer_values n).1]

/-- This is a statement about a recovered spectral input `w/2`, for every
address of the archive's certified reversible chart. -/
theorem chart_bounds (ξ : Set.range QuarticTurn.address) :
    15 / 64 ≤ ((QuarticTurn.chart.symm ξ).val / 2).re ∧
      ((QuarticTurn.chart.symm ξ).val / 2).re ≤ 17 / 64 ∧
      101 ≤ ((QuarticTurn.chart.symm ξ).val / 2).im := by
  obtain ⟨⟨hlo, hhi⟩, ht⟩ := (QuarticTurn.chart.symm ξ).property
  exact ⟨hlo, hhi, ht⟩

theorem chart_ne_real (ξ : Set.range QuarticTurn.address) (r : ℝ) :
    (QuarticTurn.chart.symm ξ).val / 2 ≠ (r : ℂ) := by
  intro h
  have ht := (chart_bounds ξ).2.2
  rw [h, ofReal_im] at ht
  norm_num at ht

/-- The raw chart coordinate also cannot be zero, the shared continued
value at the negative integer inputs. -/
theorem chart_value_ne_zero (ξ : Set.range QuarticTurn.address) : ξ.val ≠ 0 := by
  let w := QuarticTurn.chart.symm ξ
  have hξ : QuarticTurn.address w = ξ.val := congrArg Subtype.val (QuarticTurn.same_address ξ)
  have ⟨hs, ht⟩ := QuarterOriginalUnivalent.strip_spec w.property
  have h := QuartetActualSpiral.lifted_exp hs ht
  rw [← hξ]
  change UnitSpectrum.continuation (w.val / 2) ≠ 0
  rw [← h]
  exact exp_ne_zero _

/-- The marked clock uses `exp (δ * (t*I))` at a real height `t`.
Its complex extension can return to one only on the imaginary axis. -/
theorem clock_return_re_zero {δ : ℝ} (hδ : δ ≠ 0) {z : ℂ}
    (h : exp ((δ : ℂ) * z) = 1) : z.re = 0 := by
  have hn := congrArg norm h
  rw [norm_exp, norm_one, Real.exp_eq_one_iff, mul_re, ofReal_re, ofReal_im,
    zero_mul, sub_zero] at hn
  exact (mul_eq_zero.mp hn).resolve_left hδ

/-- The exact clock from the two period-640 flanks and their midpoint. Its
nonzero first return is on the imaginary clock axis. -/
theorem marked_clock_return_re_zero {η y : ℝ} (hη : η ≠ 0) (hy : y ≠ 0) {z : ℂ}
    (h : exp (↑(160 * Real.log (1 + (η / y)^2)) * z) = 1) : z.re = 0 := by
  have hs : 0 < (η / y)^2 := sq_pos_of_ne_zero (div_ne_zero hη hy)
  have hl : 0 < Real.log (1 + (η / y)^2) := Real.log_pos (by linarith)
  exact clock_return_re_zero (mul_pos (by norm_num) hl).ne' h

/-- At a literal negative real parameter of the reciprocal map, there is a
positive fixed pair. This statement uses the parameter `L` of `step`. -/
theorem negative_real_parameter_fixed_pair (a : ℝ) (ha : 0 < a) :
    ∃ p q : ℝ, 0 < p ∧ p < 1 ∧ 1 < q ∧
      Reciprocal.step (-(a : ℂ)) ((p : ℂ), (q : ℂ)) = ((p : ℂ), (q : ℂ)) := by
  let f : ℝ → ℝ := fun x => Real.exp (-a * Real.exp (a * x)) - x
  have hcont : Continuous f := by unfold f; fun_prop
  have h0 : 0 < f 0 := by simpa [f] using Real.exp_pos (-a)
  have h1 : f 1 < 0 := by
    have h : Real.exp (-a * Real.exp (a * 1)) < 1 :=
      Real.exp_lt_one_iff.mpr (mul_neg_of_neg_of_pos (neg_neg_of_pos ha) (Real.exp_pos _))
    unfold f
    linarith
  obtain ⟨p, _, hp⟩ := intermediate_value_Icc' (by norm_num : (0:ℝ) ≤ 1)
    hcont.continuousOn (show (0 : ℝ) ∈ Set.Icc (f 1) (f 0) from ⟨h1.le, h0.le⟩)
  let q := Real.exp (a * p)
  have he : Real.exp (-a * q) = p := sub_eq_zero.mp hp
  have hqp : 0 < q := Real.exp_pos _
  have hpp : 0 < p := he ▸ Real.exp_pos _
  have hpl : p < 1 := he ▸ Real.exp_lt_one_iff.mpr
    (mul_neg_of_neg_of_pos (neg_neg_of_pos ha) hqp)
  have hql : 1 < q := Real.one_lt_exp_iff.mpr (mul_pos ha hpp)
  refine ⟨p, q, hpp, hpl, hql, ?_⟩
  apply (Reciprocal.fixed_iff _ _ _).mpr
  exact ⟨by exact_mod_cast he.symm, by simp [q, ofReal_exp]⟩

/-- The resonant integer coordinate labels the imaginary parameter `L=mπi`.
A negative label yields the same geometric parameter convention as a positive one. -/
theorem resonant_parameter_re_zero (m : ℤ) : (Resonant.lift m).re = 0 := by
  simp [Resonant.lift, mul_re, mul_im]

/-- Every resonant signed integer, including the negative integers, indexes
an actual cap orbit for the original paired map on the indicated lift. -/
theorem resonant_cap_after_first (m : ℤ) (n : ℕ) :
    Reciprocal.capOrbit (Resonant.lift m) (n+1) = (Resonant.phase m, Resonant.phase m) := by
  have hn : exp (-Resonant.lift m) = Resonant.phase m := by
    rw [exp_neg, Resonant.exp_lift]
    rcases Resonant.phase_cases m with hp | hp <;> simp [hp]
  have hfixed : Reciprocal.step (Resonant.lift m) (Resonant.phase m, Resonant.phase m) =
      (Resonant.phase m, Resonant.phase m) := by
    rcases Resonant.phase_cases m with hp | hp <;>
      simp [Reciprocal.step, hp, Resonant.exp_lift, hn]
  induction n with
  | zero => simp [Reciprocal.capOrbit, Reciprocal.step, Resonant.exp_lift, hn]
  | succ n ih =>
      change Reciprocal.step (Resonant.lift m) (Reciprocal.capOrbit (Resonant.lift m) (n+1)) = _
      rw [ih, hfixed]

/-- The archive's marked Gaussian direction on the exact centerline fixed
pair at `u = π/4`. In particular the horizontal mark `(-n,0)` reads `-n`. -/
theorem marked_fixed_pair_lattice (a b : ℤ) :
    let u : ℝ := Real.pi / 4
    let L := Dottie.parameter u
    let P := Dottie.phasePair u
    let U := (Reciprocal.lifts L P).1
    let V := (Reciprocal.lifts L P).2
    Reciprocal.step L P = P ∧ V ≠ 0 ∧
      ((a : ℂ) * V + (b : ℂ) * U) / V = (a : ℂ) + (b : ℂ) * I := by
  dsimp only
  let u : ℝ := Real.pi / 4
  have hu : 0 < u := by dsimp [u]; positivity
  have hcos : Real.cos u ≠ 0 := ne_of_gt (Real.cos_pos_of_mem_Ioo
    ⟨by linarith [Real.pi_pos], by dsimp [u]; linarith [Real.pi_pos]⟩)
  have hsc : Real.sin u = Real.cos u := by
    dsimp [u]
    rw [Real.sin_pi_div_four, Real.cos_pi_div_four]
  have hA : Dottie.amplitude u = u := by
    rw [Dottie.amplitude, Dottie.eccentricity, hsc, div_mul_cancel₀ _ hcos]
  obtain ⟨hU, hV⟩ := Dottie.centerline_lifts hcos
  change Reciprocal.step (Dottie.parameter u) (Dottie.phasePair u) = Dottie.phasePair u ∧
    -Dottie.parameter u * (Dottie.phasePair u).1 ≠ 0 ∧
    _ = _
  refine ⟨Dottie.centerline_fixed hcos, ?_, ?_⟩
  · rw [hV]
    intro h
    have hi := congrArg Complex.im h
    simp [Dottie.lowerLog, hA] at hi
    linarith
  · have hv : Dottie.lowerLog u ≠ 0 := by
      intro h
      have hi := congrArg Complex.im h
      simp [Dottie.lowerLog, hA] at hi
      linarith
    have hrot : Dottie.upperLog u = I * Dottie.lowerLog u := by
      apply Complex.ext <;> simp [Dottie.upperLog, Dottie.lowerLog, hA, mul_re, mul_im]
    dsimp [Reciprocal.lifts]
    rw [hU, hV, hrot]
    apply (div_eq_iff hv).mpr
    ring

theorem negative_horizontal_mark (n : ℕ) :
    let u : ℝ := Real.pi / 4
    let V := (Reciprocal.lifts (Dottie.parameter u) (Dottie.phasePair u)).2
    (-(n + 1 : ℂ) * V) / V = -(n + 1 : ℂ) := by
  dsimp only
  apply mul_div_cancel_right₀
  exact (marked_fixed_pair_lattice 0 0).2.1

/-- The same horizontal marking also works at the exact Dottie fold.
There the physical fixed pair has scalar return multiplier one. -/
theorem negative_horizontal_mark_at_fold (n : ℕ) :
    let d := UnitSpectrum.dottie
    let L := Dottie.parameter d
    let P := Dottie.phasePair d
    let V := (Reciprocal.lifts L P).2
    Reciprocal.step L P = P ∧ deriv (Reciprocal.scalarReturn L) P.1 = 1 ∧
      (-(n + 1 : ℂ) * V) / V = -(n + 1 : ℂ) := by
  dsimp only
  let d := UnitSpectrum.dottie
  have hd : d ∈ Set.Ioo 0 (Real.pi / 2) ∧ d = Real.cos d := UnitSpectrum.dottie_spec
  obtain ⟨hfix, hmul, _⟩ := Dottie.dottie_fixed_multiplier hd.1 hd.2
  have hc : Real.cos d ≠ 0 := by rw [← hd.2]; exact hd.1.1.ne'
  have hv : (Reciprocal.lifts (Dottie.parameter d) (Dottie.phasePair d)).2 ≠ 0 := by
    change -Dottie.parameter d * (Dottie.phasePair d).1 ≠ 0
    rw [(Dottie.centerline_lifts hc).2]
    intro h
    have hIm := congrArg Complex.im h
    simp [Dottie.lowerLog] at hIm
    linarith [hd.1.1]
  exact ⟨hfix, hmul, mul_div_cancel_right₀ _ hv⟩

/-- Evaluate the Mellin correction and decode the supplied paint at the
same value obtained from the marked horizontal lattice. -/
theorem paint_at_horizontal_mark (n : ℕ) (b : ℂ) :
    let u : ℝ := Real.pi / 4
    let V := (Reciprocal.lifts (Dottie.parameter u) (Dottie.phasePair u)).2
    let s := (-(n + 1 : ℂ) * V) / V
    Reference.entireCorrection 1 s = 0 ∧ readTurnedMark (jk (tagged s b)) = b := by
  dsimp only
  rw [negative_horizontal_mark]
  exact ⟨(negative_integer_values n).1, (tagged_negative_integer n b).2.1⟩

#print axioms negative_integer_values
#print axioms unit_value
#print axioms tagged_negative_integer
#print axioms negative_integers_same_tag
#print axioms chart_bounds
#print axioms chart_ne_real
#print axioms chart_value_ne_zero
#print axioms clock_return_re_zero
#print axioms marked_clock_return_re_zero
#print axioms negative_real_parameter_fixed_pair
#print axioms resonant_parameter_re_zero
#print axioms resonant_cap_after_first
#print axioms marked_fixed_pair_lattice
#print axioms negative_horizontal_mark
#print axioms negative_horizontal_mark_at_fold
#print axioms paint_at_horizontal_mark

end
end SuperZeta.NegativeIntegerPaint
