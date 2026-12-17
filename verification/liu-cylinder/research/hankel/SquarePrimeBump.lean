import SquarePrimeMatrix

/-! Test a fixed leading coefficient in the basis (2X)^i.  An additive
allowance independent of the lower polynomial suffices by scaling only
that lower polynomial. No assertion is made for a polynomial-dependent
constant with no control under scaling. -/
noncomputable section
namespace FieldTarget.NewtonReview.SquareTest.PrimeExpansion
open Filter Topology NumberField Finset
open ArtinPrimitiveRootsConjecture EndpointReview PoleShift

variable (K : Type) [Field K] [NumberField K]

theorem energy_bump (N : ℕ) (p : ℕ → ℝ) (s : ℝ) {n : ℕ} (hn : N ≤ n) :
    energy (n+1) (bump N p s n) = energy N p + s^2 := by
  have he (i : ℕ) (hi : i ∈ range n) : bump N p s n i = keep N p i := by
    simp [bump,pad,mem_range.mp hi]
  have ht : bump N p s n n = s * 2^n := by
    simp [bump,pad,one,keep,not_lt.mpr hn]
  rw [energy,sum_range_succ,ht,mul_div_cancel_right₀ _ (by positivity),← energy_keep hn]
  exact congrArg (· + s^2) (sum_congr rfl fun i hi => by rw [he i hi])

def finiteGap (N : ℕ) (p : ℕ → ℝ) (s : ℝ) (n : ℕ) :=
  archValue K (n+1) (bump N p s n) - part K (2*n) (n+1) (bump N p s n)

theorem finite_limit (N : ℕ) (p : ℕ → ℝ) (s : ℝ) :
    Tendsto (finiteGap K N p s) atTop (𝓝 (fresh K N p)) := by
  let d := fun n : ℕ => total K (n+1) (bump N p s n) -
    part K (2*n) (n+1) (bump N p s n)
  have ht := (tendsto_pow_atTop_nhds_zero_of_lt_one
    (by norm_num : (0:ℝ) ≤ 99/100) (by norm_num)).mul_const (energy N p + s^2)
  rw [zero_mul] at ht
  have hd : Tendsto d atTop (𝓝 0) := by
    rw [tendsto_zero_iff_abs_tendsto_zero]
    refine squeeze_zero' (Eventually.of_forall fun _ => abs_nonneg _) ?_ ht
    filter_upwards [eventual_tail K,eventually_ge_atTop N] with n he hn
    have hh := he (bump N p s n)
    rw [energy_bump _ _ _ hn] at hh
    exact hh
  have hv := (fresh_limit K N p s).add hd
  rw [add_zero] at hv
  exact hv.congr (fun n => by simp only [d,finiteGap,prime_balance]; ring)

def uniformFloor (M : ℝ) : Prop :=
  ∀ (N : ℕ) (p : ℕ → ℝ), ∃ᶠ n : ℕ in atTop, -M ≤ finiteGap K N p 1 n

theorem floor_of_field (h : DedekindZetaRH K) {M : ℝ} (hM : 0 < M) :
    uniformFloor K M := by
  intro N p
  have hv : -M < fresh K N p := by
    have hp := (field_iff_fresh K).mp h N p
    rw [fresh_value] at hp
    exact (neg_neg_of_pos hM).trans_le hp
  exact ((finite_limit K N p 1).eventually_const_lt hv).frequently.mono fun _ e => e.le

theorem field_of_floor {M : ℝ} (h : uniformFloor K M) : DedekindZetaRH K := by
  have hb (N : ℕ) (p : ℕ → ℝ) : -M ≤ fresh K N p :=
    ge_of_tendsto_of_frequently (finite_limit K N p 1) (h N p)
  rw [field_iff_fresh]
  intro N p
  rw [fresh_value]
  change 0 ≤ fresh K N p
  by_contra! hn
  let r := Real.sqrt ((1+|M|) / -fresh K N p)
  have hr : r^2 * (-fresh K N p) = 1+|M| := by
    rw [show r^2 = (1+|M|) / -fresh K N p from
          Real.sq_sqrt (div_nonneg (by positivity) (neg_nonneg.mpr hn.le)),
      div_mul_cancel₀ _ (neg_ne_zero.mpr hn.ne)]
  have he : fresh K N (r • p) = r^2 * fresh K N p := by
    simp only [fresh,scale_Q]
    ring
  linarith only [hb N (r • p),he,hr,le_abs_self M]

theorem field_iff_unit_floor : DedekindZetaRH K ↔ uniformFloor K 1 :=
  ⟨fun h => floor_of_field K h zero_lt_one,field_of_floor K⟩

theorem statement_iff_unit_floor : ExtendedRiemannHypothesis.Statement ↔
    ∀ (L : Type) [Field L] [NumberField L], uniformFloor L 1 :=
  ⟨fun h L _ _ => (field_iff_unit_floor L).mp ((PaintBlock.entire_iff_field L).mp (h L)),
   fun h L _ _ => (PaintBlock.entire_iff_field L).mpr ((field_iff_unit_floor L).mpr (h L))⟩

#print axioms finite_limit
#print axioms statement_iff_unit_floor

end FieldTarget.NewtonReview.SquareTest.PrimeExpansion
end
