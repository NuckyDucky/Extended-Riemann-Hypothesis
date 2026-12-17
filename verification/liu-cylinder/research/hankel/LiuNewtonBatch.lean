import Mathlib.Analysis.Complex.Basic
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Tactic.Linarith
import Mathlib.Analysis.SpecificLimits.Basic

/-! A finite simultaneous phase estimate for sparse log-derivative moments.
The bound on the batch length is independent of the phases and stride. -/
noncomputable section
namespace FieldTarget.NewtonReview
open Metric Filter Topology

theorem finite_phases (ι : Type*) [Fintype ι] :
    ∃ B : ℕ, ∀ u : ι → ℂ, (∀ i, ‖u i‖ = 1) →
      ∃ k : ℕ, 1 ≤ k ∧ k ≤ B ∧ ∀ i, 1/2 < ((u i)^k).re := by
  classical
  obtain ⟨T,_,hT,hc⟩ := Metric.finite_approx_of_totallyBounded
    (isCompact_closedBall (0:ℂ) 1).totallyBounded (1/4) (by norm_num)
  let :=  hT.fintype
  let B := Fintype.card (ι → T)
  refine ⟨B, fun u hu => ?_⟩
  have hh (n : Fin (B+1)) (i : ι) :
      ∃ t : T, dist (u i ^ (n:ℕ)) t.val < 1/4 := by
    have h : u i ^ (n:ℕ) ∈ closedBall (0:ℂ) 1 := by
      simp [mem_closedBall, norm_pow, hu]
    obtain ⟨t, ht⟩ := Set.mem_iUnion.mp (hc h)
    obtain ⟨ht',he⟩ := Set.mem_iUnion.mp ht
    exact ⟨⟨t,ht'⟩,he⟩
  choose f hf using hh
  obtain ⟨n,m,hnm,he⟩ := Fintype.exists_ne_map_eq_of_card_lt f
    (by rw [Fintype.card_fin]; exact Nat.lt_succ_self _)
  wlog h : n.val < m.val generalizing n m
  · exact this m n hnm.symm he.symm (by omega)
  refine ⟨m.val - n.val, by omega, by omega, fun i => ?_⟩
  have hn := hf n i
  rw [he] at hn
  have hd : dist (u i ^ n.val) (u i ^ m.val) < 1/2 := by
    have ha := hf m i
    rw [dist_comm] at ha
    linarith only [ha,hn,dist_triangle (u i ^ n.val) (f m i).val (u i ^ m.val)]
  have e : u i ^ n.val - u i ^ m.val =
      u i ^ n.val * (1 - u i ^ (m.val - n.val)) := by
    rw [mul_sub, mul_one, ← pow_add, Nat.add_sub_of_le h.le]
  rw [dist_eq_norm,e,norm_mul,norm_pow,hu,one_pow,one_mul] at hd
  have hx := (Complex.re_le_norm _).trans_lt hd
  rw [Complex.sub_re,Complex.one_re] at hx
  linarith

/-- The tested orders can lie arbitrarily far apart. Here q is indexed
by the order of the Taylor coefficient (the chosen orders are k*s - 1). -/
def Batches (q : ℕ → ℝ) (R : ℝ) : Prop :=
  ∃ M : ℕ, ∀ N : ℕ, ∃ s : ℕ, N ≤ s ∧ ∀ k : ℕ, 1 ≤ k → k ≤ N →
    0 ≤ q (k*s-1) + (M:ℝ) / R^(k*s)

/-- A nonempty shell with positive multiplicities and a smaller remainder
cannot coexist with these sparse tests inside the requested radius.
The shell expansion is an explicit hypothesis. -/
theorem no_inner_shell {ι : Type*} [Fintype ι] (u : ι → ℂ) (hu : ∀ i, ‖u i‖ = 1)
    (w : ι → ℝ) (hw : ∀ i, 0 ≤ w i) (hpos : 0 < ∑ i, w i)
    {q : ℕ → ℝ} {d R : ℝ} (hd : 0 < d) (hR : d < R)
    (hshell : Tendsto (fun m : ℕ =>
      d^m * q (m-1) + ∑ i, w i * ((u i)^m).re) atTop (𝓝 0)) :
    ¬ Batches q R := by
  rintro ⟨M,hM⟩
  have hr := hd.trans hR
  obtain ⟨B,hB⟩ := finite_phases ι
  have hg : Tendsto (fun m : ℕ => (M:ℝ) * (d/R)^m) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one
      (div_nonneg hd.le hr.le) ((div_lt_one hr).mpr hR)).const_mul (M:ℝ)
  have ht : ∀ᶠ m : ℕ in atTop,
      d^m * q (m-1) + ∑ i, w i * ((u i)^m).re + (M:ℝ) * (d/R)^m <
        (∑ i, w i) * (1/2) := by
    exact (hshell.add hg).eventually (gt_mem_nhds (by linarith))
  obtain ⟨N,hN⟩ := eventually_atTop.1 ht
  obtain ⟨s,hs,hk⟩ := hM (max B N)
  obtain ⟨k,hk₁,hk₂,hu'⟩ := hB (fun i => (u i)^s)
    (by intro i; simp only [norm_pow,hu,one_pow])
  have hp : N ≤ k*s := (le_trans (le_max_right _ _) hs).trans (Nat.le_mul_of_pos_left _ hk₁)
  have ha := hN _ hp
  have hb := mul_nonneg (pow_nonneg hd.le (k*s)) (hk k hk₁ (hk₂.trans (le_max_left _ _)))
  have hc : (∑ i, w i) * (1/2) ≤ ∑ i, w i * ((u i)^(k*s)).re := by
    rw [Finset.sum_mul]
    apply Finset.sum_le_sum
    intro i _
    rw [mul_comm k s,pow_mul]
    exact mul_le_mul_of_nonneg_left (hu' i).le (hw i)
  rw [div_pow] at ha
  rw [mul_add, mul_div_assoc', mul_comm (d ^ (k*s)) (M:ℝ), mul_div_assoc] at hb
  linarith only [ha,hb,hc]

end FieldTarget.NewtonReview
#print axioms FieldTarget.NewtonReview.no_inner_shell
#print axioms FieldTarget.NewtonReview.finite_phases

