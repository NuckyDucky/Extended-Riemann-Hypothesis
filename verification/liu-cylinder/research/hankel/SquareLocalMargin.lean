import SquarePoleShift

/-! The determinant deficit only needs a quadratic upper bound near
the normalized pole values. The constants may depend on the field. -/
noncomputable section
namespace FieldTarget.NewtonReview.SquareTest.PoleShift
open Finset Filter Topology ArtinPrimitiveRootsConjecture
open EndpointReview SpectralReview

theorem completion (a b c : ℝ) :
    a * (a - 4*b + 4*c) = (a-2*b)^2 + 4*(a*c-b^2) := by ring

theorem exact_margin (a b c : ℝ) (ha : 0 < a) :
    0 ≤ a - 4*b + 4*c ↔ b^2 - a*c ≤ (a-2*b)^2 / 4 := by
  rw [← mul_nonneg_iff_of_pos_left ha,completion]
  constructor <;> intro h <;> linarith only [h]

theorem det_move (a b c u : ℝ) :
    (a+u)*(c+u/4) - (b+u/2)^2 = a*c - b^2 + u*(a-4*b+4*c)/4 := by ring

def localTest (M ε a b c : ℝ) : Prop :=
  0 < a → |a-2*b| < ε*a → |a-4*c| < ε*a → b^2-a*c ≤ M * (a-2*b)^2

theorem raises {ε : ℝ} (he : 0 < ε) (a b c M : ℝ) (hf : a-4*b+4*c < 0) :
    ∃ u : ℝ, 0 ≤ u ∧ 0 < a+u ∧ |a-2*b| < ε*(a+u) ∧ |a-4*c| < ε*(a+u) ∧
      M*(a-2*b)^2 < (b+u/2)^2 - (a+u)*(c+u/4) := by
  let x := (|a-2*b|+|a-4*c|+1)/ε-a
  let y := (4*(M*(a-2*b)^2-b^2+a*c))/(-(a-4*b+4*c))
  obtain ⟨u,hu⟩ := exists_gt (max 0 (max x y))
  obtain ⟨hu,hx,hy⟩ := (max_lt_iff.mp hu).imp_right max_lt_iff.mp
  have hb : |a-2*b|+|a-4*c|+1 < (u+a)*ε := (div_lt_iff₀ he).mp (sub_lt_iff_lt_add.mp hx)
  have hp : 0 < u+a := pos_of_mul_pos_left
    (lt_trans (by positivity : 0 < |a-2*b|+|a-4*c|+1) hb) he.le
  refine ⟨u,hu.le,by linarith only [hp], by linarith only [hb,abs_nonneg (a-4*c)],
    by linarith only [hb,abs_nonneg (a-2*b)],?_⟩
  have hz := (div_lt_iff₀ (neg_pos.mpr hf)).mp hy
  linarith only [hz,det_move a b c u]

theorem pass_limit {M ε a b c : ℝ} {A B C : ℕ → ℝ}
    (hA : Tendsto A atTop (𝓝 a)) (hB : Tendsto B atTop (𝓝 b)) (hC : Tendsto C atTop (𝓝 c))
    (h : ∀ᶠ n in atTop, localTest M ε (A n) (B n) (C n)) :
    localTest M ε a b c := by
  intro ha hb hc
  refine le_of_tendsto_of_tendsto ((hB.pow 2).sub (hA.mul hC))
    (((hA.sub (hB.const_mul 2)).pow 2).const_mul M) ?_
  filter_upwards [h, hA.eventually_const_lt ha,
    (hA.sub (hB.const_mul 2)).abs.eventually_lt (hA.const_mul ε) hb,
    (hA.sub (hC.const_mul 4)).abs.eventually_lt (hA.const_mul ε) hc] with n hn ha' hb' hc'
  exact hn ha' hb' hc'

variable (K : Type) [Field K] [NumberField K]

def nearPole : Prop :=
  ∃ M ε : ℝ, 0 < ε ∧ ∀ (N : ℕ) (p : ℕ → ℝ),
    localTest M ε (Q (9/4) (arithmetic K) N p 0) (Q (9/4) (arithmetic K) N p 1)
      (Q (9/4) (arithmetic K) N p 2)

theorem second_of_local (h : nearPole K) : Second K := by
  obtain ⟨M,ε,he,h⟩ := h
  intro N p
  let r := Q (9/4) (arithmetic K) N p
  change 4*r 1 - 4*r 2 ≤ r 0
  by_contra! hn
  obtain ⟨u,hu,ha,hb,hc,hd⟩ := raises he (r 0) (r 1) (r 2) M (by linarith only [hn])
  obtain ⟨t,ht⟩ := shifted_limit K N p u hu
  have hg : localTest M ε (r 0 + u) (r 1 + u/2) (r 2 + u/4) := by
    have hh := pass_limit (M:=M) (ε:=ε) (ht 0) (ht 1) (ht 2)
      (Eventually.of_forall fun n => h (n+1) (bump N p t n))
    rw [pow_zero,mul_one,pow_one,show u*(1/2:ℝ)=u/2 by ring,
        show u*(1/2:ℝ)^2=u/4 by ring] at hh
    exact hh
  have e : r 0 + u - 2*(r 1+u/2) = r 0 - 2*r 1 := by ring
  have f : r 0 + u - 4*(r 2+u/4) = r 0 - 4*r 2 := by ring
  have he' := hg ha (by rw [e]; exact hb) (by rw [f]; exact hc)
  rw [e] at he'
  exact hd.not_ge he'

theorem second_iff_local : Second K ↔ nearPole K := by
  refine ⟨?_,second_of_local K⟩
  intro h
  refine ⟨1/4,1,one_pos,fun N p ha _ _ => ?_⟩
  rw [show ∀ x : ℝ, 1/4*x=x/4 by intro x; ring]
  exact (exact_margin _ _ _ ha).mp (by linarith only [h N p])

theorem field_iff_local : DedekindZetaRH K ↔ nearPole K :=
  (field_iff_second K).trans (second_iff_local K)

theorem statement_iff_local :
    ExtendedRiemannHypothesis.Statement ↔
      ∀ (L : Type) [Field L] [NumberField L], nearPole L :=
  ⟨fun h L _ _ => (field_iff_local L).mp ((PaintBlock.entire_iff_field L).mp (h L)),
   fun h L _ _ => (PaintBlock.entire_iff_field L).mpr ((field_iff_local L).mpr (h L))⟩

#print axioms statement_iff_local
#print axioms second_of_local

/-- A field satisfying the mixed alternative in the companion note has
a nonnegative fresh reading. This direction is purely algebraic. -/
def mixed : Prop := ∀ N p,
    let a := Q (9/4) (arithmetic K) N p 0
    let b := Q (9/4) (arithmetic K) N p 1
    let c := Q (9/4) (arithmetic K) N p 2
    (0 < a ∧ b^2 ≤ a*c) ∨ (b ≤ 0 ∧ 0 ≤ a + 4*c)

theorem mixed_sign (h : mixed K) : ∀ n, (freshMatrix K n).PosSemidef := by
  apply (second_iff_psd K).mp
  intro N p
  specialize h N p
  dsimp only at h
  rcases h with ⟨ha,hd⟩ | ⟨hb,hc⟩
  · have he := (exact_margin _ _ _ ha).mpr ((sub_nonpos.mpr hd).trans (by positivity))
    linarith only [he]
  · linarith only [hb,hc]

theorem minor_from_field (h : DedekindZetaRH K) (N : ℕ) (p : ℕ → ℝ) :
    0 ≤ minor (9/4) (arithmetic K) N p 0 := by
  rw [minor_adjustment]
  apply add_nonneg (minor_of_field K h N p 0)
  apply mul_nonneg (by positivity)
  have h' := (field_iff_second K).mp h N p
  simp only [adjustment] at h'
  linarith only [h']

theorem field_iff_mixed : DedekindZetaRH K ↔ mixed K := by
  refine ⟨?_,fun h => (field_iff_psd K).mpr (mixed_sign K h)⟩
  intro h N p
  dsimp only
  by_cases hp : ∃ i < N, p i ≠ 0
  · left
    exact ⟨arithmetic_positive K h hp 0,sub_nonneg.mp (minor_from_field K h N p)⟩
  · push Not at hp
    have hz (m : ℕ) : Q (9/4) (arithmetic K) N p m = 0 := by
      rw [Q_real]
      exact sum_eq_zero fun i hi => by simp [hp i (mem_range.mp hi)]
    right
    simp only [hz,le_refl,mul_zero,add_zero,and_self]

/-- The estimate is needed only on the normalized surface. -/
def normalizedLocal : Prop :=
  ∃ M ε : ℝ, 0 < ε ∧ ∀ (N : ℕ) (p : ℕ → ℝ),
    let r := Q (9/4) (arithmetic K) N p
    r 0 = 1 → |1 - 2*r 1| < ε → |1 - 4*r 2| < ε →
      (r 1)^2 - r 2 ≤ M * (1 - 2*r 1)^2

theorem local_of_normalized (h : normalizedLocal K) : nearPole K := by
  obtain ⟨M,ε,he,h⟩ := h
  refine ⟨M,ε,he,?_⟩
  intro N p ha hb hc
  let r := Q (9/4) (arithmetic K) N p
  have ha' : 0 < r 0 := ha
  have e (m : ℕ) : Q (9/4) (arithmetic K) N ((Real.sqrt (r 0))⁻¹ • p) m = r m / r 0 := by
    rw [scale_Q,inv_pow,Real.sq_sqrt ha'.le,div_eq_inv_mul (r m) (r 0)]
  specialize h N ((Real.sqrt (r 0))⁻¹ • p)
  dsimp only at h
  rw [e,e,e,div_self ha'.ne'] at h
  have h1 : 1-2*(r 1/r 0) = (r 0-2*r 1)/r 0 := by field_simp
  have h2 : 1-4*(r 2/r 0) = (r 0-4*r 2)/r 0 := by field_simp
  rw [h1,h2,abs_div,abs_div,abs_of_pos ha'] at h
  have hx := h rfl ((div_lt_iff₀ ha').mpr hb) ((div_lt_iff₀ ha').mpr hc)
  field_simp at hx
  change (r 1)^2 - r 0*r 2 ≤ M*(r 0 - 2*r 1)^2
  linarith only [hx]

theorem field_iff_normalized : DedekindZetaRH K ↔ normalizedLocal K := by
  refine ⟨?_,fun h => (field_iff_local K).mpr (local_of_normalized K h)⟩
  intro h
  obtain ⟨M,ε,he,H⟩ := (field_iff_local K).mp h
  refine ⟨M,ε,he,?_⟩
  intro N p
  dsimp only
  intro ha hb hc
  specialize H N p
  unfold localTest at H
  rw [ha,mul_one,one_mul] at H
  exact H one_pos hb hc

#print axioms field_iff_normalized
#print axioms field_iff_mixed

theorem statement_iff_normalized :
    ExtendedRiemannHypothesis.Statement ↔
      ∀ (L : Type) [Field L] [NumberField L], normalizedLocal L :=
  ⟨fun h L _ _ => (field_iff_normalized L).mp ((PaintBlock.entire_iff_field L).mp (h L)),
   fun h L _ _ => (PaintBlock.entire_iff_field L).mpr ((field_iff_normalized L).mpr (h L))⟩

#print axioms statement_iff_normalized

open scoped ComplexConjugate

theorem pair_negative (z w : ℂ) (hz : z.im ≠ 0) (hw : w ≠ 0) :
    ∃ p : ℕ → ℝ, (w * read 2 p z ^ 2).re +
      (conj w * read 2 p (conj z) ^ 2).re = -2 := by
  obtain ⟨u, hu⟩ := IsAlgClosed.exists_pow_nat_eq (-1 / w) (by decide : 0 < (2 : ℕ))
  let b := u.im / z.im
  let p := fun n : ℕ => if n = 0 then u.re - b * z.re else b
  have he : read 2 p z = u := by
    simp [read, Finset.sum_range_succ, p]
    apply Complex.ext
    · simp
    · simp [b, hz]
  refine ⟨p, ?_⟩
  have e : w * read 2 p z ^ 2 = -1 := by rw [he, hu]; field_simp
  rw [read_conj, ← map_pow, ← map_mul, e]
  norm_num

#print axioms pair_negative
end FieldTarget.NewtonReview.SquareTest.PoleShift
end
