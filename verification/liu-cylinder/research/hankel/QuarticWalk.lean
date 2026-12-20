import QuarticProgress
import MemeReadout

/-!
Start at the original exp 1. Move by the residual of the original
quadratic evaluated at a one-term Stirling target. The definitions of
the iteration and the observable do not use π or the crossing point.
-/
noncomputable section
namespace FieldTarget.CylinderThesis.MemeFrame
open SuperZeta SuperZeta.Meme Set Filter Topology Real

def sampleIndex (k : ℕ) : ℕ := 1000000 * 2^k
def ordinate (k : ℕ) := lowerPi (sampleIndex k)
def walk : ℕ → ℝ
  | 0 => exp 1
  | k+1 => move (walk k) (ordinate k)

def estimate (k : ℕ) := upper (walk k)
def tolerance (k : ℕ) : ℝ := ((1:ℝ)/8)^k/10^18

theorem sample_large (k : ℕ) : 1000000 ≤ sampleIndex k := by
  have h : 0 < 2^k := by positivity
  unfold sampleIndex
  omega

theorem ordinate_inner (k : ℕ) : piHat < ordinate k ∧ ordinate k < π :=
  lowerPi_inner (sample_large k)

theorem ordinate_mem (k : ℕ) : ordinate k ∈ band :=
  ⟨(ordinate_inner k).1.le,(ordinate_inner k).2.le⟩

theorem ordinate_step (k : ℕ) : ordinate k < ordinate (k+1) := by
  have h₁ := sample_large k
  have h₂ : sampleIndex (k+1) = sampleIndex k * 2 := by
    unfold sampleIndex
    rw [pow_succ, mul_assoc]
  have h := lowerPi_increasing (show sampleIndex k - 1 < sampleIndex (k+1) - 1 by omega)
  dsimp only at h
  rwa [Nat.sub_add_cancel (by omega : 1 ≤ sampleIndex k),
    Nat.sub_add_cancel (by omega : 1 ≤ sampleIndex (k+1))] at h

private theorem endpoint_mem : exp 1 ∈ arc :=
  ⟨by linarith only [right_pi.2.1],le_rfl⟩

private theorem initial_inequality {u : ℝ} (h : u ∈ band) (hs : piHat < u) :
    rightInput u < exp 1 := by
  obtain ⟨hx,he⟩ := on_arc h
  apply lt_of_le_of_ne hx.2
  intro he'
  rw [he',upper_e] at he
  exact hs.ne he

attribute [local irreducible] ordinate

theorem walk_invariant (k : ℕ) :
    walk k ∈ arc ∧ rightInput (ordinate k) < walk k := by
  induction k with
  | zero =>
    rw [walk]
    exact ⟨endpoint_mem,initial_inequality (u := ordinate 0) (ordinate_mem 0) (ordinate_inner 0).1⟩
  | succ k ih =>
    have hm := move_control ih.1 (ordinate_mem k) ih.2
    have hr := right_decreasing (ordinate_mem k) (ordinate_mem (k+1)) (ordinate_step k)
    exact ⟨⟨(on_arc (ordinate_mem k)).1.1.trans hm.1.le,hm.2.1.le.trans ih.1.2⟩,
      hr.trans hm.1⟩

theorem walk_anti : StrictAnti walk := by
  apply strictAnti_nat_of_succ_lt
  intro k
  obtain ⟨hx,hr⟩ := walk_invariant k
  exact (move_control hx (ordinate_mem k) hr).2.1

theorem start_at_meme : estimate 0 = piHat := rfl

theorem estimate_rises : StrictMono estimate := by
  intro j k h
  have hl := (right_branch pi_right).1.le
  exact upper_decreasing (hl.trans (walk_invariant k).1.1)
    (hl.trans (walk_invariant j).1.1) (walk_anti h)

theorem estimate_inner (k : ℕ) : piHat ≤ estimate k ∧ estimate k < ordinate k := by
  obtain ⟨hx,hr⟩ := walk_invariant k
  have hl := (right_branch pi_right).1.le
  have hv := on_arc (ordinate_mem k)
  exact ⟨(upper_in_band hx).1,
    (upper_decreasing (hl.trans hv.1.1) (hl.trans hx.1) hr).trans_eq hv.2⟩

attribute [local semireducible] ordinate

theorem ordinate_error (k : ℕ) : π - ordinate k ≤ tolerance k / 25 := by
  have hn : 0 < sampleIndex k := lt_of_lt_of_le (by norm_num) (sample_large k)
  apply (lowerPi_bounds hn).2.trans
  have hc : (sampleIndex k:ℝ)^3 = 10^18 * (8:ℝ)^k := by
    unfold sampleIndex
    push_cast
    rw [mul_pow,← pow_mul,mul_comm k,pow_mul]
    norm_num
  rw [hc,tolerance,div_pow,one_pow]
  field_simp
  linarith only [pi_bounds.2]

theorem walk_error (k : ℕ) : walk k - rightInput π ≤ 2*tolerance k := by
  induction k with
  | zero =>
    rw [walk,tolerance,pow_zero]
    linarith only [right_pi.2.2]
  | succ k ih =>
    obtain ⟨hx,hr⟩ := walk_invariant k
    have hm := (move_control hx (ordinate_mem k) hr).2.2
    have h := on_arc (ordinate_mem k)
    have hv := (distance_to_crossing h.1).2
    rw [h.2] at hv
    have ht : tolerance (k+1) = tolerance k / 8 := by
      unfold tolerance
      rw [pow_succ]
      ring
    rw [walk,ht]
    linarith only [ih,hm,hv,ordinate_error k,h.1.1,show 0 ≤ tolerance k by
      unfold tolerance; positivity]

/-- Quantitative convergence from below, including the original anchor. -/
theorem estimate_error (k : ℕ) :
    0 < π - estimate k ∧ π - estimate k ≤ ((1:ℝ)/8)^k/10^18 := by
  refine ⟨sub_pos.mpr ((estimate_inner k).2.trans (ordinate_inner k).2),?_⟩
  change π - upper (walk k) ≤ tolerance k
  linarith only [(distance_to_crossing (walk_invariant k).1).1,walk_error k]

theorem walk_limit : Tendsto walk atTop (𝓝 (rightInput π)) := by
  have h := (tendsto_pow_atTop_nhds_zero_of_lt_one
    (show (0:ℝ) ≤ 1/8 by norm_num) (by norm_num)).div_const (10^18:ℝ)
  have h' : Tendsto (fun k => rightInput π + 2*tolerance k) atTop (𝓝 (rightInput π)) := by
    simpa [tolerance] using (h.const_mul 2).const_add (rightInput π)
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h'
  · exact fun k => (walk_invariant k).1.1
  · intro k
    linarith only [walk_error k]

theorem estimate_limit : Tendsto estimate atTop (𝓝 π) := by
  have h := (continuous_upper.tendsto _).comp walk_limit
  rw [right_pi.1] at h
  exact h

/-- Every step preserves the labels on the certified ellipse. -/
theorem walk_labels (k : ℕ) {a b : ℕ} (h : a^2 + 23*b^2 ≤ 64000^2) :
    rounded (estimate k) a b = rounded π a b ∧
    decode (rounded (estimate k) a b) = (a,b) := by
  have hy : piHat ≤ estimate k ∧ estimate k ≤ π := upper_in_band (walk_invariant k).1
  have hp : piHat ≤ π := by linarith only [anchor.1]
  exact ⟨(rounded_eq hy (b_bound h)).trans (rounded_eq ⟨hp,le_rfl⟩ (b_bound h)).symm,
    recover h hy⟩

#print axioms estimate_rises
#print axioms estimate_error
#print axioms estimate_limit
#print axioms walk_labels
end FieldTarget.CylinderThesis.MemeFrame
