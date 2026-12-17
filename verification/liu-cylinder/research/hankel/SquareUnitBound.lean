import SquareNullLimit

/-! The bound on the normalized input can depend arbitrarily on the
field and the length. Existence at unbounded lengths suffices. -/
noncomputable section
namespace FieldTarget.NewtonReview.SquareTest
open Filter Topology Finset ArtinPrimitiveRootsConjecture

def UnitBound (b : ℕ → ℂ) (N : ℕ) : Prop :=
  ∃ C : ℝ, ∀ p : ℕ → ℝ, Q (9/4) b N p 0 = 1 → Q (9/4) b N p 2 ≤ C

theorem scale_Q (b : ℕ → ℂ) (N : ℕ) (p : ℕ → ℝ) (m : ℕ) (x : ℝ) :
    Q (9/4) b N (x • p) m = x^2 * Q (9/4) b N p m := by
  simp only [Q_real,Pi.smul_apply,smul_eq_mul,mul_sum]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  ring

theorem bound_positive {b : ℕ → ℂ} {N : ℕ} (h : UnitBound b N) :
    ∃ C : ℝ, ∀ p : ℕ → ℝ, 0 < Q (9/4) b N p 0 →
      Q (9/4) b N p 2 ≤ C * Q (9/4) b N p 0 := by
  obtain ⟨C,hC⟩ := h
  refine ⟨C, fun p hp => ?_⟩
  let x := Q (9/4) b N p 0
  have hx : 0 < x := hp
  have he : Q (9/4) b N ((Real.sqrt x)⁻¹ • p) 0 = 1 := by
    rw [scale_Q, inv_pow, Real.sq_sqrt hx.le]
    exact inv_mul_cancel₀ hx.ne'
  have hh := hC _ he
  rw [scale_Q, inv_pow, Real.sq_sqrt hx.le, inv_mul_le_iff₀ hx,mul_comm x C] at hh
  exact hh

theorem null_at_length {b : ℕ → ℂ} {N : ℕ} (h : UnitBound b N)
    {r p : ℕ → ℝ} (hr : 0 < Q (9/4) b N r 0) (hp : Q (9/4) b N p 0 = 0) :
    Q (9/4) b N p 2 ≤ 0 := by
  obtain ⟨C,hC⟩ := bound_positive h
  obtain ⟨s,hs,hs'⟩ : ∃ s : ℝ, s ≠ 0 ∧ 0 ≤ polar b N p r 0 * s := by
    rcases le_total 0 (polar b N p r 0) with hi|hi
    · exact ⟨1,one_ne_zero,by simpa⟩
    · exact ⟨-1,by norm_num,by simpa⟩
  have hc (m : ℕ) : Tendsto (fun x : ℝ => Q (9/4) b N (p + (s*x) • r) m)
      (𝓝[>] 0) (𝓝 (Q (9/4) b N p m)) := by
    have hcont : Continuous (fun x : ℝ => Q (9/4) b N (p + (s*x) • r) m) := by
      simp_rw [blend]
      fun_prop
    simpa using hcont.continuousWithinAt (s:=Set.Ioi 0) (x:=0) |>.tendsto
  have hh : Q (9/4) b N p 2 ≤ C * Q (9/4) b N p 0 := by
    refine le_of_tendsto_of_tendsto (hc 2) ((hc 0).const_mul C) ?_
    filter_upwards [self_mem_nhdsWithin] with x hx
    have hx' : 0 < x := hx
    apply hC
    rw [blend,hp,zero_add,← mul_assoc]
    exact add_pos_of_nonneg_of_pos (mul_nonneg hs' hx'.le)
      (mul_pos hr (sq_pos_of_ne_zero (mul_ne_zero hs hx'.ne')))
  simpa only [hp,mul_zero] using hh

variable (K : Type) [Field K] [NumberField K]

theorem null_of_bounded (h : ∀ M : ℕ, ∃ N ≥ M, UnitBound (arithmetic K) N) :
    NullTest (arithmetic K) := by
  intro N p hp
  let u := fun _ : ℕ => (1:ℝ)
  have ha : read 1 u (1/2) ≠ 0 := by simp [u,read]
  have he : Tendsto (fun n : ℕ => 2*n) atTop atTop :=
    tendsto_atTop_mono (fun n => show n ≤ 2*n by omega) tendsto_id
  obtain ⟨m,hm⟩ := (he.eventually (arithmetic_late K ha)).exists
  obtain ⟨M,hM,hb⟩ := h (max N (m+1))
  obtain ⟨hn,hm'⟩ := max_le_iff.mp hM
  have hr : 0 < Q (9/4) (arithmetic K) M (keep (m+1) (pad m u)) 0 := by
    rw [extend _ hm',Q,padded,zero_add]
    exact hm
  rw [← extend (arithmetic K) hn p 2]
  exact null_at_length hb hr (by rw [extend _ hn,hp])

theorem field_iff_bounded : DedekindZetaRH K ↔
    ∀ M : ℕ, ∃ N ≥ M, UnitBound (arithmetic K) N := by
  constructor
  · intro h M
    exact ⟨M,le_rfl,1/4,fun p hp => by linarith only [hp,cap_of_field K h M p]⟩
  · exact fun h => (field_iff_null K).mpr (null_of_bounded K h)

theorem statement_iff_bounded : _root_.ExtendedRiemannHypothesis.Statement ↔
    ∀ (L : Type) [Field L] [NumberField L], ∀ M : ℕ, ∃ N ≥ M,
      UnitBound (arithmetic L) N :=
  ⟨fun h L _ _ => (field_iff_bounded L).mp ((PaintBlock.entire_iff_field L).mp (h L)),
   fun h L _ _ => (PaintBlock.entire_iff_field L).mpr ((field_iff_bounded L).mpr (h L))⟩

end FieldTarget.NewtonReview.SquareTest
open FieldTarget.NewtonReview.SquareTest
#print axioms null_at_length
#print axioms null_of_bounded
#print axioms field_iff_bounded
#print axioms statement_iff_bounded
