import SquareNull

/-! The high monomials provide a fixed positive comparison direction.
If an input has negative first reading, the null test forces all its
translates to stay below that same negative level after normalization.
The pole limit excludes this. -/
noncomputable section
namespace FieldTarget.NewtonReview.SquareTest
open Filter Topology ArtinPrimitiveRootsConjecture

variable (K : Type) [Field K] [NumberField K]

theorem negative_step (h : NullTest (arithmetic K)) {N : ℕ} {p : ℕ → ℝ}
    (hp : Q (9/4) (arithmetic K) N p 0 < 0) :
    4 * Q (9/4) (arithmetic K) N p 2 ≤ Q (9/4) (arithmetic K) N p 0 := by
  let b := arithmetic K
  let u := fun _ : ℕ => (1:ℝ)
  have hl : Tendsto (fun n : ℕ => (2:ℝ)^n * Q (9/4) b 1 u n) atTop (𝓝 (1/16)) := by
    simpa [read,u,b] using arithmetic_limit K 1 u
  have he : Tendsto (fun n : ℕ => 2*n) atTop atTop :=
    tendsto_atTop_mono (fun n => show n ≤ 2*n by omega) tendsto_id
  have hf : Tendsto (fun n : ℕ => 2*n+2) atTop atTop :=
    tendsto_atTop_mono (fun n => show n ≤ 2*n+2 by omega) tendsto_id
  have hh : (1/16:ℝ) * (4 * Q (9/4) b N p 2) ≤ Q (9/4) b N p 0 * (1/16) := by
    refine le_of_tendsto_of_tendsto ((hl.comp he).mul_const _) ((hl.comp hf).const_mul _) ?_
    filter_upwards [eventually_ge_atTop N,(hl.comp he).eventually
      (lt_mem_nhds (by norm_num : (0:ℝ) < 1/16))] with n hn hn'
    have hr : 0 < Q (9/4) b (n+1) (pad n u) 0 := by
      rw [Q,padded,zero_add]
      exact pos_of_mul_pos_right (show 0 < (2:ℝ)^(2*n) * Q (9/4) b 1 u (2*n) from hn')
        (by positivity)
    have hm : N ≤ n+1 := by omega
    have hx := compare_signs h (by rw [extend b hm];exact hp :
      Q (9/4) b (n+1) (keep N p) 0 < 0) hr
    rw [extend b hm,extend b hm] at hx
    have hy : Q (9/4) b 1 u (2*n) * Q (9/4) b N p 2 ≤
        Q (9/4) b N p 0 * Q (9/4) b 1 u (2*n+2) := by
      simpa only [Q,padded,zero_add,show 2+2*n=2*n+2 by omega] using hx
    change (2:ℝ)^(2*n) * Q (9/4) b 1 u (2*n) * (4 * Q (9/4) b N p 2) ≤
      Q (9/4) b N p 0 * (2^(2*n+2) * Q (9/4) b 1 u (2*n+2))
    rw [pow_add]
    linarith only [mul_le_mul_of_nonneg_left hy (by positivity : (0:ℝ) ≤ 2^(2*n))]
  change 4 * Q (9/4) b N p 2 ≤ Q (9/4) b N p 0
  linarith only [hh]

theorem nonnegative_of_null (h : NullTest (arithmetic K)) (N : ℕ) (p : ℕ → ℝ) :
    0 ≤ Q (9/4) (arithmetic K) N p 0 := by
  by_contra! hn
  have bound (n : ℕ) :
      (2:ℝ)^(2*n) * Q (9/4) (arithmetic K) N p (2*n) ≤ Q (9/4) (arithmetic K) N p 0 := by
    induction n with
    | zero => simp
    | succ n ih =>
      have hp : Q (9/4) (arithmetic K) (n+N) (pad n p) 0 < 0 := by
        rw [Q,padded,zero_add]
        exact neg_of_mul_neg_right (ih.trans_lt hn) (by positivity)
      have hh : 4 * Q (9/4) (arithmetic K) N p (2*n+2) ≤
          Q (9/4) (arithmetic K) N p (2*n) := by
        simpa only [Q,padded,zero_add,show 2+2*n=2*n+2 by omega] using negative_step K h hp
      rw [Nat.mul_succ,pow_add,mul_assoc,show (2:ℝ)^2=4 by norm_num]
      exact (mul_le_mul_of_nonneg_left hh (by positivity)).trans ih
  have he : Tendsto (fun n : ℕ => 2*n) atTop atTop :=
    tendsto_atTop_mono (fun n => show n ≤ 2*n by omega) tendsto_id
  have ha := le_of_tendsto ((arithmetic_limit K N p).comp he) (Eventually.of_forall bound)
  exact hn.not_ge ((by positivity : 0 ≤ (read N p (1/2)).re^2 / 16).trans ha)

theorem field_of_nonnegative (h : ∀ (N : ℕ) (p : ℕ → ℝ),
    0 ≤ Q (9/4) (arithmetic K) N p 0) : DedekindZetaRH K := by
  refine (field_iff_pole K).mpr fun N p hp => ⟨0,?_⟩
  rw [minor_agree K N p hp]
  have hh (x : ℝ) : 0 ≤ Q (9/4) (atTwo K) N p 0 * (x*x) +
      (2 * Q (9/4) (atTwo K) N p 1) * x + Q (9/4) (atTwo K) N p 2 := by
    obtain ⟨u,hu,he⟩ := linear_reading K N p x
    have hl := h (1+N) u
    rw [adjustment,he,hu,hp] at hl
    simpa using hl
  have hd := discrim_le_zero hh
  simp only [discrim] at hd
  rw [minor]
  linarith only [hd]

theorem field_iff_null : DedekindZetaRH K ↔ NullTest (arithmetic K) := by
  constructor
  · intro h N p hp
    linarith only [cap_of_field K h N p,hp]
  · exact fun h => field_of_nonnegative K (nonnegative_of_null K h)

end FieldTarget.NewtonReview.SquareTest
open FieldTarget.NewtonReview.SquareTest
#print axioms negative_step
#print axioms nonnegative_of_null
#print axioms field_iff_null
