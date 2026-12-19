import SparseSuccess

/-!
A comparison between two values on the same horizontal row. The interior
sample has half the distance to the critical line. Neither a derivative
nor a division by a sampled value is needed.
-/
noncomputable section
namespace FieldTarget.CylinderThesis.HalfStep
open Filter Topology Complex Set StripCover ArtinPrimitiveRootsConjecture
open AreaReview AreaReview.Scale

def inward (w : ℂ) : ℂ := ⟨1/2 + (w.re - 1/2)/2, w.im⟩

theorem inward_right {w : ℂ} (hw : w ∈ right) : inward w ∈ right := by
  change 1/2 < w.re ∧ w.re < 1 at hw
  change 1/2 < 1/2 + (w.re-1/2)/2 ∧ 1/2 + (w.re-1/2)/2 < 1
  constructor <;> linarith [hw.1,hw.2]

theorem pair_eq (x y : ℝ) : (⟨x,y⟩ : ℂ) = (x:ℂ) + (y:ℂ) * I := by
  apply Complex.ext <;> simp

theorem inward_cont : Continuous inward := by
  unfold inward
  simp only [pair_eq]
  fun_prop

theorem pair_limit {a b : ℕ → ℝ} {z : ℂ} (ha : Tendsto a atTop (𝓝 z.re))
    (hb : Tendsto b atTop (𝓝 z.im)) :
    Tendsto (fun j => (⟨a j,b j⟩ : ℂ)) atTop (𝓝 z) := by
  have ht := (continuous_ofReal.continuousAt.tendsto.comp ha).add
    ((continuous_ofReal.continuousAt.tendsto.comp hb).mul_const I)
  simpa only [pair_eq,Function.comp_def,re_add_im] using ht

/-- Propagating even one zero inward would force the entire function
to vanish, since the new zeros accumulate at a finite point. -/
theorem propagate {F : ℂ → ℂ} (hf : Differentiable ℂ F)
    (hp : ∀ z ∈ right, F z = 0 → F (inward z) = 0)
    {s : ℂ} (hs : s ∈ right) (hz : F s = 0) : F = fun _ => 0 := by
  let a := s.re - 1/2
  have ha : 0 < a := sub_pos.mpr hs.1
  let u : ℕ → ℂ := fun n => ⟨1/2 + (1/2 : ℝ)^n * a, s.im⟩
  let t : ℂ := ⟨1/2,s.im⟩
  have h : ∀ n, u n ∈ right ∧ F (u n) = 0 := by
    intro n
    induction n with
    | zero =>
      have e : u 0 = s := by apply Complex.ext <;> simp [u,a]
      rw [e]
      exact ⟨hs,hz⟩
    | succ n ih =>
      have e : u (n+1) = inward (u n) := by
        apply Complex.ext <;> simp [u,inward,pow_succ]
        ring
      rw [e]
      exact ⟨inward_right ih.1,hp _ ih.1 ih.2⟩
  have hv : Tendsto u atTop (𝓝[≠] t) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_,.of_forall fun n => ?_⟩
    · apply pair_limit
      have ht := tendsto_pow_atTop_nhds_zero_of_lt_one
        (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num : (1:ℝ)/2 < 1)
      · simpa [u,t] using (ht.mul_const a).const_add ((1:ℝ)/2)
      · exact tendsto_const_nhds
    · change u n ≠ t
      intro e
      have hl := (h n).1.1
      rw [e] at hl
      exact lt_irrefl _ hl
  have h₀ : AnalyticOnNhd ℂ (fun _ : ℂ => (0:ℂ)) univ := fun _ _ => analyticAt_const
  refine AnalyticOnNhd.eq_of_frequently_eq (z₀ := t)
    (fun z _ => hf.analyticAt z) h₀ ?_
  intro he
  obtain ⟨n,hn⟩ := (hv.eventually he).exists
  exact hn (h n).2

variable (K : Type) [Field K] [NumberField K]

theorem witness (hb : ¬ DedekindZetaRH K) :
    ∃ z ∈ right, mixedThetaEntireReading K z = 0 ∧
      mixedThetaEntireReading K (inward z) ≠ 0 := by
  have hd := mixedThetaEntireReading_differentiable K
  rw [field_iff_sparse, sparse_iff hd.differentiableOn, thin_iff hd.differentiableOn] at hb
  push Not at hb
  obtain ⟨s,hs,hz⟩ := hb
  by_contra h
  push Not at h
  have he := propagate hd h hs hz
  obtain ⟨m,_,ho,_⟩ := entire_order K hs hz
  obtain ⟨w,hw⟩ := (near_order K ho).exists
  exact hw (congrFun he w)

def lattice (j : ℕ) (z : ℂ) : Prop :=
  (∃ k : ℤ, z.re = (k:ℝ) / j) ∧ (∃ k : ℤ, z.im = (k:ℝ) / j)

theorem round_real (x : ℝ) :
    ∃ k : ℕ → ℤ, Tendsto (fun j => (k j : ℝ) / j) atTop (𝓝 x) := by
  by_cases hx : 0 ≤ x
  · refine ⟨fun j => ⌊x * j⌋₊,?_⟩
    simpa [Function.comp_def] using
      (tendsto_nat_floor_mul_div_atTop hx).comp tendsto_natCast_atTop_atTop
  · refine ⟨fun j => -(⌊(-x) * j⌋₊ : ℤ),?_⟩
    have hn := (tendsto_nat_floor_mul_div_atTop (neg_nonneg.mpr (le_of_not_ge hx))).comp
      (tendsto_natCast_atTop_atTop (R := ℝ))
    simpa [Function.comp_def, neg_div] using hn.neg

theorem round_complex (z : ℂ) :
    ∃ w : ℕ → ℂ, (∀ j, lattice j (w j)) ∧ Tendsto w atTop (𝓝 z) := by
  obtain ⟨a,ha⟩ := round_real z.re
  obtain ⟨b,hb⟩ := round_real z.im
  exact ⟨fun j => ⟨(a j:ℝ)/j, (b j:ℝ)/j⟩,
    fun j => ⟨⟨a j,rfl⟩,⟨b j,rfl⟩⟩,pair_limit ha hb⟩

/-- One comparison per grid point. A is a fixed allowed factor, and η is
an additive tolerance. The second argument need not be on the same mesh. -/
def MeshAt (P : ℂ → ℂ) (b j : ℕ) (A η : ℝ) : Prop :=
  ∀ w ∈ rightBox b, lattice j w → ‖P (inward w)‖ ≤ A * ‖P w‖ + η

/-- Any converging row of samples in the open strip eventually lies in
a fixed box and all larger boxes. -/
theorem captured {w : ℕ → ℂ} {z : ℂ} (hw : Tendsto w atTop (𝓝 z))
    (hz : z ∈ right) : ∃ B : ℕ, ∀ᶠ j in atTop, ∀ b ≥ B, w j ∈ rightBox b := by
  obtain ⟨r,hr,hs⟩ := Metric.nhds_basis_closedBall.mem_iff.mp
    (show right ∈ 𝓝 z from (isOpen_Ioo.preimage continuous_re : IsOpen right).mem_nhds hz)
  obtain ⟨B,hB⟩ := captures (isCompact_closedBall z r) hs
  refine ⟨B,?_⟩
  filter_upwards [hw.eventually (Metric.closedBall_mem_nhds z hr)] with j hj b hb
  exact hB b hb hj

/-- Evaluate truncations at moving sample points in a compact part
of the right half-strip. The truncation and grid indices are independent. -/
theorem paired_limit {w : ℕ → ℂ} {z : ℂ} (hw : Tendsto w atTop (𝓝 z))
    (hz : z ∈ right) {m : ℕ → ℕ} (hm : Tendsto m atTop atTop) :
    Tendsto (fun j => paired K (m j) (w j)) atTop (𝓝 (mixedThetaEntireReading K z)) := by
  obtain ⟨B,hB⟩ := captured hw hz
  have hf := ((mixedThetaEntireReading_differentiable K).continuous.tendsto z).comp hw
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨M,hM⟩ := paired_approx K B (half_pos hε)
  filter_upwards [hB,hm.eventually (eventually_ge_atTop M),
    (Metric.tendsto_nhds.mp hf) (ε/2) (half_pos hε)] with j hj h1 h2
  have h3 : dist (paired K (m j) (w j)) (mixedThetaEntireReading K (w j)) < ε/2 := by
    rw [dist_comm,dist_eq_norm]
    exact hM _ h1 _ (hj B le_rfl)
  exact lt_of_le_of_lt (dist_triangle _ (mixedThetaEntireReading K (w j)) _)
    ((add_lt_add h3 h2).trans_eq (add_halves ε))

/-- A single missing zero at the inner point supplies a fixed positive
tolerance. For every fixed finite factor all sufficiently late grids fail,
even when the box size is chosen after the measurements. -/
theorem no_late_mesh (hb : ¬ DedekindZetaRH K) {m : ℕ → ℕ}
    (hm : Tendsto m atTop atTop) :
    ∃ B : ℕ, ∃ η : ℝ, 0 < η ∧ ∀ A : ℝ, ∀ᶠ j in atTop,
      ∀ b ≥ B, ¬ MeshAt (paired K (m j)) b j A η := by
  obtain ⟨z,hz,h₀,h₁⟩ := witness K hb
  obtain ⟨w,hw,hw'⟩ := round_complex z
  obtain ⟨B,hB⟩ := captured hw' hz
  let V := ‖mixedThetaEntireReading K (inward z)‖
  have hv : 0 < V := norm_pos_iff.mpr h₁
  refine ⟨B,V/2,half_pos hv,?_⟩
  intro A
  have hₐ := (paired_limit K hw' hz hm).norm
  rw [h₀,norm_zero] at hₐ
  have hᵢ := (paired_limit K ((inward_cont.tendsto z).comp hw') (inward_right hz) hm).norm
  have hlt : A * 0 + V/2 < V := by linarith
  filter_upwards [hB,Tendsto.eventually_lt
    ((hₐ.const_mul A).add_const (V/2)) hᵢ hlt] with j hj hh b hbr hp
  exact hh.not_ge (hp (w j) (hj b hbr) (hw j))

/-- Necessary and sufficient local version. The factor can depend on
the requested box and must stay finite as the mesh is refined. -/
theorem local_mesh_iff {m : ℕ → ℕ} (hm : Tendsto m atTop atTop) :
    DedekindZetaRH K ↔ ∀ R : ℕ, ∃ A : ℝ, 0 ≤ A ∧
      ∃ᶠ j in atTop, ∃ b ≥ R, MeshAt (paired K (m j)) b j A 0 := by
  constructor
  · intro h R
    have hd := mixedThetaEntireReading_differentiable K
    rw [field_iff_sparse, sparse_iff hd.differentiableOn, thin_iff hd.differentiableOn] at h
    have hc : IsCompact (rightBox R) := isCompact_Icc.reProdIm isCompact_Icc
    obtain ⟨a,ha,hl⟩ := hc.exists_forall_le' hd.continuous.continuousOn.norm
      (a := 0) (fun z hz => norm_pos_iff.mpr (h z (rightBox_subset hz)))
    obtain ⟨T,hT⟩ := (hc.image inward_cont).exists_bound_of_continuousOn
      hd.continuous.continuousOn
    obtain ⟨B,hB⟩ := captures (hc.image inward_cont) (by
      rintro _ ⟨z,hz,rfl⟩
      exact inward_right (rightBox_subset hz))
    obtain ⟨M,hM⟩ := paired_approx K R (half_pos ha)
    obtain ⟨N,hN⟩ := paired_approx K B (show (0:ℝ) < 1 by norm_num)
    refine ⟨(|T|+1)/(a/2),by positivity,Eventually.frequently ?_⟩
    filter_upwards [hm.eventually (eventually_ge_atTop M),
      hm.eventually (eventually_ge_atTop N)] with j hj hnj
    refine ⟨R,le_rfl,?_⟩
    intro w hw _
    have hw' : inward w ∈ inward '' rightBox R := ⟨w,hw,rfl⟩
    have hb := norm_sub_norm_le (mixedThetaEntireReading K w) (paired K (m j) w)
    have hv : a/2 ≤ ‖paired K (m j) w‖ := by
      linarith only [hb,hl w hw,hM _ hj w hw]
    have hu := norm_sub_norm_le (paired K (m j) (inward w))
      (mixedThetaEntireReading K (inward w))
    rw [norm_sub_rev] at hu
    have ht : ‖paired K (m j) (inward w)‖ ≤ |T|+1 := by
      linarith only [hu,hT _ hw',le_abs_self T,hN _ hnj _ (hB B le_rfl hw')]
    rw [add_zero]
    exact ht.trans (by
      calc
        _ = (|T|+1)/(a/2) * (a/2) := (div_mul_cancel₀ _ (half_pos ha).ne').symm
        _ ≤ _ := mul_le_mul_of_nonneg_left hv (by positivity))
  · intro h
    by_contra hb
    obtain ⟨B,η,hη,hB⟩ := no_late_mesh K hb hm
    obtain ⟨A,_,hA⟩ := h B
    obtain ⟨j,⟨b,hb',hp⟩,hj⟩ := (hA.and_eventually (hB A)).exists
    exact hj b hb' fun w hw hq => (hp w hw hq).trans (add_le_add_right hη.le _)

end FieldTarget.CylinderThesis.HalfStep
end
#print axioms FieldTarget.CylinderThesis.HalfStep.witness
#print axioms FieldTarget.CylinderThesis.HalfStep.no_late_mesh
#print axioms FieldTarget.CylinderThesis.HalfStep.local_mesh_iff
