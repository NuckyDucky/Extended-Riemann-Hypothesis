import OptimalChannels

namespace CylinderBand.Twelve
open PrimeHorn Real MeasureTheory Set Filter Finset CylinderBand.Order CylinderBand.Sieve
open FieldTarget.PrimePairs FieldTarget.PrimePairs.ClassReadout
open scoped Classical
noncomputable section

/-- The scalar prime prefix read from the third trace column of the cylinder. -/
def scalarPrefix (P : PlaceChoices) (N : ℕ) (x : ℝ) : ℝ :=
  ∑ p ∈ cut (sample N) true x, ((p:ℝ)-1)/(p:ℝ)^2 * restrictedMark P p

private theorem channel_sum {ι : Type} (S : Finset ι) (u : ι → Label → ℝ) (k : Idx) :
    channel (fun i => ∑ p ∈ S, u p i) k = ∑ p ∈ S, channel (u p) k := by
  unfold channel
  simp only [Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]

private theorem shell_sum {ι : Type} (S : Finset ι) (u : ι → Fin 4 → ℝ) (r : Fin 4) :
    shell (fun j => ∑ p ∈ S, u p j) r = ∑ p ∈ S, shell (u p) r := by
  unfold shell
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]

private theorem shell_sub (u v : Fin 4 → ℝ) (r : Fin 4) :
    shell (fun j => u j - v j) r = shell u r - shell v r := by
  simp only [shell, mul_sub, sum_sub_distrib]

private theorem shell_mul (u : Fin 4 → ℝ) (w : ℝ) (r : Fin 4) :
    shell (fun j => w * u j) r = w * shell u r := by
  unfold shell
  simp_rw [← mul_left_comm w, ← Finset.mul_sum]
  ring

private theorem shell_prime (P : PlaceChoices) (p : ℕ) :
    primeFactor p * shell (traceRow (paintAt P p)) 0 =
      ((p:ℝ)-1)/(p:ℝ)^2 * restrictedMark P p := by
  have hres : (0:Fin 4) = res (paintAt P p).1 ↔ p % 12 = 1 := by
    change (0:Fin 4) = res (p % 12) ↔ p % 12 = 1
    unfold res
    by_cases h : p % 12 = 1
    · simp only [h, ite_true]
    · simp only [h, ite_false, iff_false]
      split_ifs <;> intro he <;> have hv := congrArg Fin.val he <;> omega
  have hval : A (col (paintAt P p).2) 2 = signedPrimeCoefficient P p := by
    rcases possible P p with h|h|h <;> norm_num [paintAt, kindAt, h, col, A]
  rw [shell_row, hval, restrictedMark]
  by_cases h : p % 12 = 1
  · rw [ite_eq_left (hres.mpr h), ite_eq_left h]
    unfold primeFactor
    ring
  · rw [ite_eq_right (fun he => h (hres.mp he)), ite_eq_right h]
    ring

/-- The projection removes the common affine drift and reads the prime marks
in the original scalar normalization. -/
theorem shell_state_eq (P : PlaceChoices) (N : ℕ) (z : Label → ℝ) (x : ℝ) :
    shell (fun j => channel (Order.state P N z true x) (j,2)) 0 =
      scalarPrefix P N x - shell (fun j => channel z (j,2)) 0 := by
  let S := cut (sample N) true x
  have hpick (i : Label) (hi : i ∈ labels) (p : ℕ) :
      classWeight P i.1 i.2 p = primeFactor p * pick i (paintAt P p) := by
    rw [← weight_match P hi]
    unfold lane pick
    split_ifs <;> ring
  have h (j : Fin 4) : channel (Order.state P N z true x) (j,2) =
      (∑ p ∈ S, primeFactor p * traceRow (paintAt P p) j) - channel z (j,2) := by
    let q (i : Label) := ∑ p ∈ S, classWeight P i.1 i.2 p
    change channel (fun i => q i - x/24 - z i) (j,2) = _
    rw [channel_sub, centered]
    have hq : channel q (j,2) =
        channel (fun i => ∑ p ∈ S, primeFactor p * pick i (paintAt P p)) (j,2) := by
      unfold channel
      refine sum_congr rfl fun i hi => ?_
      rw [show q i = ∑ p ∈ S, primeFactor p * pick i (paintAt P p) from
        sum_congr rfl fun p _ => hpick i hi p]
    have hne : (j, (2 : Fin 3)) ≠ ((0,0) : Idx) := by
      intro he
      have hv := congrArg (fun k : Idx => k.2.val) he
      change (2 : ℕ) = 0 at hv
      omega
    rw [ite_eq_right hne, sub_zero, hq, channel_sum]
    congr 1
    refine sum_congr rfl fun p hp => ?_
    have hmem : paintAt P p ∈ labels :=
      paint_mem P (sample_unit N p (Finset.mem_filter.mp hp).1)
    have hs : channel (fun i => primeFactor p * pick i (paintAt P p)) (j,2) =
        primeFactor p * channel (fun i => pick i (paintAt P p)) (j,2) := by
      unfold channel
      rw [Finset.mul_sum]
      exact sum_congr rfl fun _ _ => by ring
    rw [hs, channel_pick _ hmem]
    rfl
  simp_rw [h]
  rw [shell_sub, shell_sum]
  congr 1
  exact sum_congr rfl fun p _ => (shell_mul _ _ _).trans (shell_prime P p)

def tracePower (P : PlaceChoices) (T a : ℝ) (z : Label → ℝ) (x : ℝ) : ℝ :=
  exp x * ∑ j : Fin 4, (channel (sieveState P T a z true x) (j,2))^2

theorem tracePower_integrableOn (P : PlaceChoices) (T a b : ℝ) (z : Label → ℝ) :
    IntegrableOn (tracePower P T a z) (Icc a b) := by
  unfold tracePower
  simp only [Finset.mul_sum]
  exact integrable_finsetSum _ fun j _ => channelPower_integrableOn P T a b z true (j,2)

private theorem traceSquares_le (u : Label → ℝ) :
    (∑ j : Fin 4, (channel u (j,2))^2) ≤ ∑ k, (channel u k)^2 := by
  let e : Fin 4 ↪ Idx := ⟨fun j => (j,2), fun _ _ h => congrArg Prod.fst h⟩
  calc
    _ = ∑ k ∈ (Finset.univ : Finset (Fin 4)).map e, (channel u k)^2 := by
      rw [Finset.sum_map]
      rfl
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun _ _ _ => sq_nonneg _)

theorem tracePower_integral_le_optimalEnergy (P : PlaceChoices) (T a b : ℝ) :
    (∫ x in Icc a b, tracePower P T a (optimalOffset P T a b) x) ≤ optimalEnergy P T a b := by
  unfold optimalEnergy integratedPower
  apply setIntegral_mono_on (tracePower_integrableOn P T a b _) (totalPower_integrableOn P T a b _ true)
    measurableSet_Icc
  intro x _
  exact mul_le_mul_of_nonneg_left (traceSquares_le _) (exp_pos x).le

private theorem shell_sq (u : Fin 4 → ℝ) :
    (shell u 0)^2 ≤ 16 * ∑ j, (u j)^2 := by
  rw [← shell_energy]
  exact single_le_sum (fun j _ => sq_nonneg (shell u j)) (mem_univ (0 : Fin 4))

private theorem scalarPrefix_measurable (P : PlaceChoices) (N : ℕ) :
    Measurable (scalarPrefix P N) := by
  unfold scalarPrefix
  simp only [cut, ite_true, Finset.sum_filter]
  refine Finset.measurable_sum _ fun p _ => ?_
  exact Measurable.ite (p := fun x => log p ≤ x) measurableSet_Ici
    measurable_const measurable_const

/-- Pass from the sifted trace to the prime-only scalar, retaining the
explicit omitted-power error on the full integration interval. -/
theorem scalarPrefix_integral_bound (P : PlaceChoices) {T a b : ℝ} (hT : 0 ≤ T)
    (ha : 9/10*T ≤ a) (hab : a ≤ b) (hb : b ≤ 11/10*T) :
    ∃ z₀ : ℝ, (∫ x in Icc a b, exp x * (scalarPrefix P (cutoff T) x - z₀)^2) ≤
      32 * (∫ x in Icc a b, tracePower P T a (optimalOffset P T a b) x) +
        73728 * (b-a) * T^2 * exp (-(13/50*T)) := by
  let z := optimalOffset P T a b
  let z₀ := shell (fun j => channel z (j,2)) 0
  let C := 73728 * T^2 * exp (-(13/50*T))
  let F (x : ℝ) := exp x * (scalarPrefix P (cutoff T) x - z₀)^2
  let G (x : ℝ) := 32 * tracePower P T a z x + C
  have h (x : ℝ) (hx : x ∈ Icc a b) : F x ≤ G x := by
    let u := sieveState P T a z true x
    let v := errorVec P T a x true
    let y := shell (fun j => channel u (j,2)) 0
    let e := shell (fun j => channel v (j,2)) 0
    have hstate : Order.state P (cutoff T) z true x = fun i => u i - v i := by
      funext i
      simp [u, v, sieveState]
    have hread : scalarPrefix P (cutoff T) x - z₀ = y - e := by
      rw [← shell_state_eq, hstate]
      simp only [channel_sub, shell_sub, y, e]
    have hy := mul_le_mul_of_nonneg_left (shell_sq (fun j => channel u (j,2))) (exp_pos x).le
    have he₁ := (shell_sq (fun j => channel v (j,2))).trans
      (mul_le_mul_of_nonneg_left (traceSquares_le v) (by norm_num))
    rw [parseval] at he₁
    have he₂ := mul_le_mul_of_nonneg_left he₁ (exp_pos x).le
    have hv := vector_sq P hT ha (hx.2.trans hb) true
    have hd : (y-e)^2 ≤ 2 * (y^2 + e^2) := by nlinarith only [sq_nonneg (y+e)]
    have hd' := mul_le_mul_of_nonneg_left hd (exp_pos x).le
    unfold F G C tracePower
    rw [hread]
    change exp x * (y-e)^2 ≤
      32 * (exp x * ∑ j : Fin 4, (channel u (j,2))^2) + 73728 * T^2 * exp (-(13/50*T))
    change exp x * y^2 ≤ _ at hy
    change exp x * e^2 ≤ _ at he₂
    change exp x * norm2 v ≤ _ at hv
    linarith only [hd', hy, he₂, hv]
  have ht := (tracePower_integrableOn P T a b z).const_mul 32
  have hc : IntegrableOn (fun _ => C) (Icc a b) := integrableOn_const measure_Icc_lt_top.ne
  have hg : IntegrableOn G (Icc a b) := ht.add hc
  have hfm : Measurable F := continuous_exp.measurable.mul
    (((scalarPrefix_measurable P (cutoff T)).sub measurable_const).pow_const (2:ℕ))
  have hf : IntegrableOn F (Icc a b) := hg.mono_nonneg hfm.aestronglyMeasurable
    (ae_of_all _ fun _ => by unfold F; positivity)
    (by filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Icc] with x hx; exact h x hx)
  refine ⟨z₀, (setIntegral_mono_on hf hg measurableSet_Icc h).trans_eq ?_⟩
  change (∫ x in Icc a b, 32 * tracePower P T a z x + C) = _
  rw [integral_add ht hc, integral_const_mul, setIntegral_const, volume_real_Icc_of_le hab, smul_eq_mul]
  unfold C z
  ring

end
end CylinderBand.Twelve

#print axioms CylinderBand.Twelve.shell_state_eq
#print axioms CylinderBand.Twelve.tracePower_integrableOn
#print axioms CylinderBand.Twelve.tracePower_integral_le_optimalEnergy
#print axioms CylinderBand.Twelve.scalarPrefix_integral_bound

-- Lean prints the mangled internal names for the private helper proofs.
 #print axioms CylinderBand.Twelve.channel_sum
 #print axioms CylinderBand.Twelve.shell_sum
 #print axioms CylinderBand.Twelve.shell_sub
 #print axioms CylinderBand.Twelve.shell_mul
 #print axioms CylinderBand.Twelve.shell_prime
 #print axioms CylinderBand.Twelve.traceSquares_le
 #print axioms CylinderBand.Twelve.shell_sq
 #print axioms CylinderBand.Twelve.scalarPrefix_measurable
