import LiuFrequency

/-! Negative half moment comparison and cofinal transfer for the closed windows.
The geometric construction of the sampling array is in AffineProbe.md. -/
noncomputable section
namespace OrbAffine
open FieldTarget.MinimalCompositum FieldTarget.LiuFrequency Finset
set_option maxHeartbeats 900000

theorem lower {t z : ℝ} (ht : 1 ≤ t) (hz : 1 ≤ z) :
    3*t^2 - z^2 ≤ 2*t^3*z⁻¹ := by
  rw [← div_eq_mul_inv,le_div_iff₀ (by linarith : 0 < z)]
  nlinarith only [mul_nonneg (sq_nonneg (z-t)) (show 0 ≤ z+2*t by linarith)]

theorem upper {t z : ℝ} (ht : 1 ≤ t) (hz : 1 ≤ z) :
    t^4*z⁻¹ ≤ 2*t^3+2*(z^2-t^2)^2 := by
  rw [← div_eq_mul_inv,div_le_iff₀ (by linarith : 0 < z)]
  have ht0 : 0 ≤ t := by linarith
  by_cases e : t ≤ 2*z
  · nlinarith only [mul_le_mul_of_nonneg_left e (pow_nonneg ht0 3),
      mul_nonneg (sq_nonneg (z^2-t^2)) (show 0 ≤ z by linarith)]
  · have k : 3*t^2 ≤ 4*(t^2-z^2) := by
      nlinarith [mul_nonneg (show 0 ≤ t-2*z by linarith) (show 0 ≤ t+2*z by linarith)]
    have e' := mul_le_mul k k (by positivity) (by nlinarith)
    have ht3 := pow_nonneg ht0 3
    have d := mul_le_mul_of_nonneg_left hz (show 0 ≤ 2*t^3+2*(z^2-t^2)^2 by positivity)
    nlinarith only [d,e',ht3,sq_nonneg (t^2)]

variable {I : Type} [Fintype I]

/-- z_i = sqrt(1+sample average), t = sqrt(1+population average). -/
theorem reciprocal (t : ℝ) (z : I → ℝ) (ht : 1 ≤ t) (hz : ∀ i, 1 ≤ z i)
    (hm : (∑ i, z i ^ 2) = (Fintype.card I : ℝ)*t^2)
    (hv : (∑ i, (z i ^ 2 - t^2)^2) ≤ (Fintype.card I : ℝ)*(2*t^3)) :
    (Fintype.card I : ℝ) ≤ t*(∑ i, (z i)⁻¹) ∧
    t*(∑ i, (z i)⁻¹) ≤ (Fintype.card I : ℝ)*6 := by
  have l := sum_le_sum (s := univ) (fun i _ => lower ht (hz i))
  have u := sum_le_sum (s := univ) (fun i _ => upper ht (hz i))
  rw [sum_sub_distrib,hm,sum_const,card_univ,nsmul_eq_mul,←mul_sum] at l
  rw [←mul_sum,sum_add_distrib,sum_const,card_univ,nsmul_eq_mul,←mul_sum] at u
  have ht0 : 0 < t := by linarith
  constructor
  · apply le_of_mul_le_mul_left _ (show 0 < t^2 by positivity)
    linarith only [l]
  · apply le_of_mul_le_mul_left _ (show 0 < t^3 by positivity)
    linarith only [u,hv]

/-- Orthogonality of centered columns is enough for the variance calculation. -/
theorem diagonal_sum {J : Type} [Fintype J] (f : I → J → ℝ)
    (h : ∀ i k, i ≠ k → (∑ j, f i j * f k j) = 0) :
    (∑ j, (∑ i, f i j)^2) = ∑ i, ∑ j, (f i j)^2 := by
  classical
  simp only [sq,sum_mul,mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_comm]
  exact sum_eq_single_of_mem i (mem_univ i) (fun k _ hk => h k i hk)

/-- x i j is the normalized contribution of block i to line j. -/
theorem variance {J : Type} [Fintype J] (x : I → J → ℝ) (m : I → ℝ)
    (z : J → ℝ) (t : ℝ) (ht : 1 ≤ t)
    (hx : ∀ i j, 0 ≤ x i j ∧ x i j ≤ 2*t)
    (hn : ∀ j, (∑ i, x i j) = z j ^ 2 - 1)
    (hm : ∀ i, (∑ j, x i j) = (Fintype.card J : ℝ)*m i)
    (ha : (∑ i, m i) = t^2-1)
    (orth : ∀ i k, i ≠ k → (∑ j, (x i j-m i)*(x k j-m k)) = 0) :
    (∑ j, (z j ^ 2 - t^2)^2) ≤ (Fintype.card J : ℝ)*(2*t^3) := by
  have id : ∀ j, z j ^ 2 - t^2 = ∑ i, (x i j-m i) := by
    intro j
    rw [sum_sub_distrib,hn,ha]
    ring
  simp_rw [id]
  rw [diagonal_sum (fun i j => x i j-m i) orth]
  calc
    _ ≤ ∑ i, (2*t*(Fintype.card J : ℝ))*m i := by
      apply sum_le_sum
      intro i _
      have eq : ∀ j, (x i j-m i)^2 = (x i j)^2 - (2*m i)*(x i j) + (m i)^2 :=
        fun _ => by ring
      simp_rw [eq]
      rw [sum_add_distrib,sum_sub_distrib,← mul_sum,sum_const,card_univ,nsmul_eq_mul,hm]
      have k := sum_le_sum (s := univ) (fun j _ =>
        mul_le_mul_of_nonneg_right (hx i j).2 (hx i j).1)
      rw [← mul_sum,hm] at k
      simp_rw [← sq] at k
      linarith only [k, mul_nonneg (show (0:ℝ) ≤ Fintype.card J by positivity)
        (sq_nonneg (m i))]
    _ ≤ _ := by
      rw [← mul_sum,ha]
      have ht0 : 0 ≤ t := by linarith
      linarith only [mul_nonneg (show (0:ℝ) ≤ Fintype.card J by positivity) ht0]

def Small (c : ℝ → ℝ → ℝ) : Prop :=
  ∀ κ : ℝ, 0 < κ → κ < 1/2 → ∃ δ > 0, ∀ U₀ : ℝ, ∃ U ≥ U₀, 0 ≤ U ∧
    c U ((1+δ)*U) ≤ Real.exp (κ*U)

/-- Absorb fixed constants while preserving one common choice of width. -/
theorem transfer {c b : ℝ → ℝ → ℝ}
    (h : ∀ δ : ℝ, 0 < δ → ∃ T : ℝ, ∀ U ≥ T, b U ((1+δ)*U) ≤ 72*(1+c U ((1+δ)*U)))
    (hc : Small c) : Small b := by
  intro κ hk hk'
  obtain ⟨δ,hd,w⟩ := hc (κ/2) (by linarith) (by linarith)
  obtain ⟨T,ht⟩ := h δ hd
  refine ⟨δ,hd,fun U₀ => ?_⟩
  obtain ⟨U,hU,hu,e⟩ := w (max U₀ (max T (288/κ)))
  change max U₀ (max T (288/κ)) ≤ U at hU
  rw [max_le_iff,max_le_iff] at hU
  have m : 144 ≤ Real.exp (κ/2*U) := by
    have v := (div_le_iff₀ hk).mp hU.2.2
    linarith [Real.add_one_le_exp (κ/2*U)]
  refine ⟨U,hU.1,hu,(ht U hU.2.1).trans ?_⟩
  rw [show κ*U = κ/2*U+κ/2*U by ring,Real.exp_add]
  nlinarith only [e,m,mul_nonneg (sub_nonneg.mpr m) (Real.exp_pos (κ/2*U)).le]

theorem original : Small closedPrimeArea ↔ cofinalPrimeAreaExponent = 0 := by
  rw [← cofinalRelativeNonsplitArea_iff_exponent_zero]
  simp only [Small,DyadicPrimeWindow.CofinalPositiveCellArea,positiveArea_eq_closedPrimeArea]

theorem compare (c : ℝ → ℝ → ℝ)
    (h : ∀ δ : ℝ, 0 < δ → ∃ T : ℝ, ∀ U ≥ T,
      let V := (1+δ)*U
      c U V ≤ 72*(1+closedPrimeArea U V) ∧ closedPrimeArea U V ≤ 72*(1+c U V)) :
    Small c ↔ Test := by
  rw [criterion,←original]
  constructor
  · apply transfer
    intro δ hd
    obtain ⟨T,e⟩ := h δ hd
    exact ⟨T,fun U hu => (e U hu).2⟩
  · apply transfer
    intro δ hd
    obtain ⟨T,e⟩ := h δ hd
    exact ⟨T,fun U hu => (e U hu).1⟩

end OrbAffine
end

#print axioms OrbAffine.reciprocal
#print axioms OrbAffine.diagonal_sum
#print axioms OrbAffine.variance
#print axioms OrbAffine.compare
