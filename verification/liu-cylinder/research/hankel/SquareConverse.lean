import SquarePairSum

/-! Reverse direction for the field test. The field hypothesis is used only
to obtain real nodes and nonnegative weights here. The forward implication
in SquareInfinite needs no such input. -/
noncomputable section
namespace FieldTarget.NewtonReview.SquareTest
open Complex Filter Finset Topology NumberField ArtinPrimitiveRootsConjecture
open scoped ComplexConjugate

variable (K : Type) [Field K] [NumberField K]

theorem real_square_of_field (h : DedekindZetaRH K) {x : ℂ} (hx : D K x = 0) :
    ∃ t : ℝ, 0 ≤ t ∧ x = -(t:ℂ) := by
  obtain ⟨u,rfl⟩ := IsAlgClosed.exists_pow_nat_eq x (by decide : 0 < 2)
  have hp := parabolic K hx
  rw [norm_pow,Complex.sq_norm,Complex.normSq_apply,pow_two,mul_re] at hp
  let s := 1/2+u
  have hr : s.re = 1/2+u.re := by norm_num [s]
  have hl : 0 < s.re := by nlinarith [sq_nonneg (u.re+1/2)]
  have hu : s.re < 1 := by nlinarith [sq_nonneg (u.re-1/2)]
  have he : mixedThetaEntireReading K s = 0 := by
    rw [factorD]
    change D K ((1/2+u-1/2)^2) = 0
    rw [add_sub_cancel_left,hx]
  have hh := (dedekindZetaRH_iff_strip (mixedThetaContinuation_isDedekind K)).mp h
    s hl hu ((mixedThetaEntireReading_zero_iff K s hl hu).mp he)
  have hz : u.re = 0 := by linarith
  exact ⟨u.im^2,sq_nonneg _,by apply Complex.ext <;> simp [pow_two,hz]⟩

theorem q_interval (h : DedekindZetaRH K) (i : Copies K) :
    ∃ t : ℝ, q K i = t ∧ 0 < t ∧ (9/4)*t ≤ 1 := by
  obtain ⟨t,ht,he⟩ := real_square_of_field K h (is_root K i)
  refine ⟨(9/4+t)⁻¹,?_,by positivity,?_⟩
  · simp [q,node,he]
  · rw [← div_eq_mul_inv,div_le_one (by positivity)]
    linarith

theorem real_filter (h : DedekindZetaRH K) (N : ℕ) (p : ℕ → ℝ) (m : ℕ) (i : Copies K) :
    ∃ v t : ℝ, filtered K N p m i = v ∧ q K i = t ∧ 0 ≤ v := by
  obtain ⟨t,he,ht,ht'⟩ := q_interval K h i
  have hr : conj (read N p (q K i)) = read N p (q K i) := by
    rw [← read_conj,he,Complex.conj_ofReal]
  obtain ⟨r,hr⟩ := Complex.conj_eq_iff_real.mp hr
  refine ⟨(t-(9/4)*t^2)*t^m*r^2,t,?_,he,?_⟩
  · rw [filtered,hr,he,weight]
    push_cast
    rfl
  · apply mul_nonneg _ (sq_nonneg _)
    apply mul_nonneg _ (pow_nonneg ht.le _)
    nlinarith [mul_le_mul_of_nonneg_left ht' ht.le]

theorem pair_of_field (h : DedekindZetaRH K) (N : ℕ) (p : ℕ → ℝ) (m : ℕ)
    (i j : Copies K) :
    0 ≤ pairTerm (filtered K N p m i) (q K i) (filtered K N p m j) (q K j) := by
  obtain ⟨v,x,hv,hx,h₁⟩ := real_filter K h N p m i
  obtain ⟨w,y,hw,hy,h₂⟩ := real_filter K h N p m j
  rw [hv,hx,hw,hy,pair_real]
  exact mul_nonneg (mul_nonneg h₁ h₂) (sq_nonneg _)

theorem minor_of_field (h : DedekindZetaRH K) (N : ℕ) (p : ℕ → ℝ) (m : ℕ) :
    0 ≤ minor (9/4) (atTwo K) N p m := by
  have hs := minor_series K N p m
  have ht : 0 ≤ 2 * minor (9/4) (atTwo K) N p m := by
    rw [← hs.tsum_eq]
    exact tsum_nonneg fun i => pair_of_field K h N p m i.1 i.2
  linarith

theorem field_iff_minors : DedekindZetaRH K ↔ Minors (9/4) (atTwo K) :=
  ⟨fun h N p => ⟨0, minor_of_field K h N p 0⟩,field_of_minors_only K⟩

theorem field_iff_all_shifts : DedekindZetaRH K ↔
    ∀ (N : ℕ) (p : ℕ → ℝ) (m : ℕ), 0 ≤ minor (9/4) (atTwo K) N p m :=
  ⟨minor_of_field K, fun h => field_of_minors_only K fun N p => ⟨0,h N p 0⟩⟩

theorem statement_iff_difference : _root_.ExtendedRiemannHypothesis.Statement ↔
    ∀ (L : Type) [Field L] [NumberField L] (N : ℕ) (p : ℕ → ℝ), ∃ t : ℕ,
      0 ≤ (LiuMoments.H (LiuMoments.diff (scaled (9/4) (atTwo L) N p t)) 2).det :=
  ⟨fun h L _ _ => (minors_iff_difference (by norm_num) _).mp
    ((field_iff_minors L).mp ((PaintBlock.entire_iff_field L).mp (h L))),statement_of_difference⟩

end FieldTarget.NewtonReview.SquareTest
end
#print axioms FieldTarget.NewtonReview.SquareTest.field_iff_minors
#print axioms FieldTarget.NewtonReview.SquareTest.statement_iff_difference
