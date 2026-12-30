import WingPrec
import OrbPrior

/-! ## One frame captures all the high and low sectors at a scale

Adapted from Comparison/FrameExistence, OpenAI math revision
0a7d702ba75db81ba09de7600adeefcd637588c1, Apache-2.0.
An explicit frame is enough. Its mass never exceeds 1/2, so later read charges have no positive tail.
-/
noncomputable section
set_option linter.concreteInstances false
set_option maxRecDepth 5000
set_option maxHeartbeats 950000

namespace OrbArithmetic.Half
open OAI.NumberTheory.Transcendence.Tensor (Plane)
open OAI.NumberTheory.ExtendedRiemannHypothesis
open Primes Resonance ReadFrame MeasureTheory Filter
open Reflection.Mirror (reflY reflY_zero reflY_one)
open scoped Classical RealInnerProductSpace Topology
open FieldTarget.WordTrial (rate)

variable {q : ℕ} {sa : ScaleParams}

structure Frame (s : Scale q sa) (r : ReadFrame) : Prop where
  window : Window s r.F
  bottom (x : Plane) (hy : x 1 ≤ 0) : max ⟪finalSite,x⟫ 0 ≤ r.cell.support x
  width : (1 / 2 - (s.N : ℝ)⁻¹) / 100 ≤ rate r
  integral : 1 / 2 - (s.N : ℝ)⁻¹ ≤
    (r.F ⊔ Profile.span r.anchors).mass - (Profile.span r.anchors).mass
  upper : r.F.mass ≤ 1/2
  placement (P : Momentum) (hs : P.s = 1) :
    (∃ u ∈ r.anchors, ((3 / 4 : ℝ) : EReal) < P.coord u) ∨
    (∃ x, P = .of x ∧ x 0 = 1 ∧
      ∀ i, ∃ u ∈ r.shares i, ((3 / 4 : ℝ) : EReal) < P.coord u)

variable (L : ℝ) (x : Plane)

private def a : Plane := !₂[4, -4 * L]
private def b : Plane := !₂[-4 * L, 4]

private def tip : Fin 3 → Plane :=
  ![axis, (2 : ℝ) • axis - a L, (2 : ℝ) • axis - b L]

private def frame : ReadFrame where
  anchors := {a L, b L}
  shares i := {tip L i}

private lemma dot_a : ⟪a L, x⟫ = 4 * (x 0 - L * x 1) := by
  simp [a, plane_inner]
  ring

private lemma dot_b : ⟪b L, x⟫ = 4 * (x 1 - L * x 0) := by
  simp [b, plane_inner]
  ring

private lemma profile :
    (frame L).F x = min (max (x 0) 0)
      (min (max (2 * x 0 - ⟪a L, x⟫) 0) (max (2 * x 0 - ⟪b L, x⟫) 0)) := by
  apply eq_of_forall_le_iff
  intro t
  simp [F, Profile.le_mask_apply, Profile.span, Cell.profile_apply, frame, tip,
    Fin.forall_fin_succ, inner_sub_left, real_inner_smul_left]

private lemma profile_le : (frame L).F x ≤ max (x 0) 0 := by
  rw [profile]
  exact min_le_left ..

private lemma profile_pos :
    0 < (frame L).F x ↔ 0 < x 0 ∧ ⟪a L, x⟫ < 2 * x 0 ∧ ⟪b L, x⟫ < 2 * x 0 := by
  simp [profile]

variable {L x}

private lemma nonpos (hL : 0 ≤ L) (h : x 1 ≤ 0) : (frame L).F x = 0 := by
  refine le_antisymm (le_of_not_gt fun hpos => ?_) ((frame L).F.nonneg _)
  obtain ⟨hx,ha,_⟩ := (profile_pos _ _).mp hpos
  rw [dot_a] at ha
  linarith only [ha,hx,mul_nonpos_of_nonneg_of_nonpos hL h]

lemma mass_half (hL : 0 ≤ L) : (frame L).F.mass ≤ 1/2 := by
  let f := (frame L).F
  let g := (⇑f) ∘ reflY
  have hf : Integrable f angular := f.integrable
  have hg : Integrable g angular := (measurePreserving_angular reflY).integrable_comp_of_integrable hf
  have big : (∫ x, f x + g x ∂angular) ≤ ∫ x : Plane, max (x 0) 0 ∂angular := by
    refine integral_mono (hf.add hg) (Continuous.integrable_angular (by fun_prop)) ?_
    intro P
    change (frame L).F P + (frame L).F (reflY P) ≤ max (P 0) 0
    rcases le_total (P 1) 0 with h|h
    · rw [nonpos hL h,zero_add]
      simpa only [reflY_zero] using profile_le L (reflY P)
    · rw [nonpos hL (show (reflY P) 1 ≤ 0 by simpa using h),add_zero]
      exact profile_le L P
  have eg : ∫ P, g P ∂angular = ∫ P, f P ∂angular :=
    (measurePreserving_angular reflY).integral_comp reflY.toHomeomorph.measurableEmbedding _
  rw [Spread.horizontal,integral_add hf hg,eg] at big
  change (∫ P, f P ∂angular) ≤ 1/2
  linarith only [big]

private lemma in_sector (hL : 0 < L) (h : x ∈ Spread.sector L⁻¹ L) :
    (frame L).cell.support x ≤ 0 ∧ (frame L).F x = x 0 := by
  have ha : ⟪a L, x⟫ ≤ 0 := by
    rw [dot_a]
    exact mul_nonpos_of_nonneg_of_nonpos (by norm_num) (sub_nonpos.mpr
      ((inv_mul_le_iff₀ hL).mp h.2.1))
  have hb : ⟪b L, x⟫ ≤ 0 := by
    rw [dot_b]
    exact mul_nonpos_of_nonneg_of_nonpos (by norm_num) (sub_nonpos.mpr h.2.2)
  constructor
  · simp [cell, frame, ha, hb]
  · rw [profile, max_eq_left h.1.le]
    refine min_eq_left (le_min (le_max_of_le_left ?_) (le_max_of_le_left ?_)) <;>
      linarith [h.1]

private lemma no_escape {P : Momentum} (hL : 1 ≤ L) (hs : P.s = 1)
    (ha : P.coord (a L) ≤ ((3 / 4 : ℝ) : EReal))
    (hb : P.coord (b L) ≤ ((3 / 4 : ℝ) : EReal)) :
    P ∈ Set.range Momentum.of := by
  -- Rigid approximants satisfy the same inequalities. Thus they stay
  -- in a compact ball, whose image in momentum space is closed.
  suffices P ∈ Momentum.of '' Metric.closedBall 0 (L+3) from Set.image_subset_range _ _ this
  apply ((isCompact_closedBall ..).image Momentum.continuous_of).isClosed.mem_of_tendsto
    P.tendsto_rigid_of
  filter_upwards [
      (Momentum.stableObs_s.eq 1).eventually (P := P) (by rw [hs, EReal.coe_one]),
      ((Momentum.stableObs_coord _).le _).eventually ha,
      ((Momentum.stableObs_coord _).le _).eventually hb]
    with x hx ax bx
  rw [Momentum.of_s, EReal.coe_eq_coe_iff] at hx
  rw [Momentum.of_coord, EReal.coe_le_coe_iff] at ax bx
  refine ⟨x, mem_closedBall_zero_iff.mpr ?_, rfl⟩
  rw [dot_a, hx] at ax
  rw [dot_b, hx] at bx
  have hx₁ : 0 ≤ x 1 := le_of_not_gt fun bad => by
    linarith only [ax,mul_nonpos_of_nonneg_of_nonpos (show 0 ≤ L by linarith) bad.le]
  have hi : x 1 ≤ L + 1 := by linarith only [bx]
  rw [← sq_le_sq₀ (norm_nonneg x) (by linarith only [hL] : 0 ≤ L + 3),plane_norm_sq,hx]
  nlinarith [pow_le_pow_left₀ hx₁ hi 2]

private lemma wide {s : Scale q sa} (hL : 1 ≤ L)
    (h₁ : ((s.m:ℝ)^100)^120 ≤ L) (h₂ : 8 * (s.N:ℝ) ≤ L) :
    Frame s (frame L) := by
  have pos : 0 < L := by linarith
  have hn : 0 < (s.N:ℝ) := by exact_mod_cast s.m_pos.trans_le s.m_le_N
  have hm : 1 / 2 - (s.N:ℝ)⁻¹ ≤ Spread.mass L⁻¹ L := by
    refine le_trans (sub_le_sub le_rfl ?_) (Spread.mass_lower (inv_nonneg.mpr pos.le) pos)
    rw [show 4*L⁻¹ + 4*L⁻¹ = 8/L by rw [div_eq_mul_inv]; ring,
      ← one_div, div_le_div_iff₀ pos hn,one_mul]
    exact h₂
  constructor
  · refine ⟨profile_le L, fun p hp => ⟨profile_le L, ?_⟩⟩
    intro P hP
    apply (in_sector pos (x := P) _).2
    have B : 1 ≤ p.B := by linarith only [p.B_ge]
    have ht : p.T ≤ L := (pow_le_pow_left₀ p.B_pos.le hp 120).trans h₁
    have e : L⁻¹ ≤ p.eta :=
      inv_anti₀ (pow_pos p.B_pos 2) ((pow_le_pow_right₀ B (by decide : 2 ≤ 120)).trans ht)
    exact ⟨hP.1,(mul_le_mul_of_nonneg_right e hP.1.le).trans hP.2.1,
      hP.2.2.trans (mul_le_mul_of_nonneg_right ht hP.1.le)⟩
  · intro P hy
    apply max_le _ ((frame L).cell.support_nonneg_apply P)
    rw [finalSite,real_inner_smul_left,axis_inner]
    by_cases h : P 0 ≤ 0
    · exact le_trans (mul_nonpos_of_nonneg_of_nonpos (by norm_num) h)
        ((frame L).cell.support_nonneg_apply P)
    have est := (frame L).cell.inner_le_support
      (Cell.mem_hull (show a L ∈ (frame L).anchors by simp [frame])) P
    rw [dot_a] at est
    linarith only [h,est,mul_nonpos_of_nonneg_of_nonpos pos.le hy]
  · unfold rate
    refine (div_le_div_of_nonneg_right hm (by norm_num : (0:ℝ) ≤ 100)).trans ?_
    rw [Cell.width_sup_seg_sub,div_eq_inv_mul]
    apply Spread.mul_mass_le
    · exact Continuous.integrable_angular (by fun_prop)
    · exact fun _ => le_max_right ..
    · intro x hx
      apply le_max_of_le_left
      rw [finalSite,real_inner_smul_left,axis_inner,one_div]
      exact (le_sub_self_iff _).mpr (in_sector pos hx).1
  · refine le_trans hm ?_
    let g := Profile.span (frame L).anchors
    let f := (frame L).F ⊔ g
    have hf := f.continuous.integrable_angular
    have hg := g.continuous.integrable_angular
    change Spread.mass L⁻¹ L ≤ f.mass - g.mass
    rw [Profile.mass, Profile.mass, ← integral_sub hf hg, ← one_mul (Spread.mass L⁻¹ L)]
    refine Spread.mul_mass_le _ (hf.sub hg) (fun _ => sub_nonneg.mpr (le_max_right ..)) ?_
    intro x hx
    rw [one_mul]
    obtain ⟨h, he⟩ := in_sector pos hx
    have : g x ≤ 0 := h
    exact (he.ge.trans (le_max_left _ (g x))).trans ((le_sub_self_iff _).mpr this)
  · exact mass_half pos.le
  · intro P hs
    refine or_iff_not_imp_left.mpr ?_
    intro h
    push Not at h
    have ha := h (a L) (by simp [frame])
    have hb := h (b L) (by simp [frame])
    obtain ⟨x, rfl⟩ := no_escape hL hs ha hb
    rw [Momentum.of_s, ← EReal.coe_one, EReal.coe_eq_coe_iff] at hs
    rw [Momentum.of_coord, EReal.coe_le_coe_iff] at ha hb
    refine ⟨x, rfl, hs, ?_⟩
    intro i
    refine ⟨tip L i, Finset.mem_singleton_self _, ?_⟩
    rw [Momentum.of_coord, EReal.coe_lt_coe_iff]
    fin_cases i <;> simp [tip, inner_sub_left, real_inner_smul_left] <;> linarith

theorem exists_frame (s : Scale q sa) : ∃ r, Frame s r := by
  let L := max 1 (max (((s.m:ℝ)^100)^120) (8 * (s.N:ℝ)))
  exact ⟨frame L, wide (le_max_left _ _) ((le_max_left _ _).trans (le_max_right _ _))
    ((le_max_right _ _).trans (le_max_right _ _))⟩

#print axioms mass_half
#print axioms exists_frame
end OrbArithmetic.Half
