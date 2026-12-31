import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic
noncomputable section
open Filter
open scoped Topology
namespace PrimeOrb.Placement
def lam (J c : ℝ) := 2*J+98+c^2*J
def beta (J c : ℝ) := 1-(J-1)/lam J c

variable {J c : ℝ}
theorem beta_range (hJ : 100000 ≤ J) (_hc : 0 ≤ c) :
    1/2 < beta J c ∧ beta J c < 1 := by
  have hj : 0<J := by linarith
  have hl : 0<lam J c := by unfold lam; positivity
  unfold beta
  constructor
  · field_simp
    unfold lam
    linarith [mul_nonneg (sq_nonneg c) hj.le]
  · exact sub_lt_self _ (div_pos (by linarith) hl)

theorem beta_zero (hJ : 100000 ≤ J) :
    beta J 0 = 1/2+50/(2*J+98) := by
  have hp : 0<2*J+98 := by linarith
  simp only [beta,lam,zero_pow (by decide : 2≠0),zero_mul,add_zero]
  field_simp
  ring

theorem beta_strict (hJ : 100000 ≤ J) (hc : 0<c) :
    beta J 0 < beta J c := by
  have hj : 0<J := by linarith
  have hl : 0<lam J 0 := by unfold lam; positivity
  have h : lam J 0 < lam J c := by
    simp only [lam,zero_pow (by decide : 2≠0),zero_mul,add_zero]
    exact lt_add_of_pos_right _ (by positivity)
  unfold beta
  exact sub_lt_sub_left (div_lt_div_of_pos_left (by linarith) hl h) _

theorem beta_limit (hJ : 100000 ≤ J) :
    Tendsto (beta J) (𝓝[>] 0) (𝓝 (beta J 0)) := by
  have hl : 0<lam J 0 := by simp [lam]; linarith
  have ha : ContinuousAt (lam J) 0 := by unfold lam; fun_prop
  have hb : ContinuousAt (beta J) 0 :=
    continuousAt_const.sub (continuousAt_const.div ha hl.ne')
  exact hb.continuousWithinAt

theorem choose_width (hJ : 100000 ≤ J) {x : ℝ} (hx : beta J 0 < x) :
    ∃ c : ℝ, 0<c ∧ c^2*J<2 ∧ beta J c<x := by
  have h : ContinuousWithinAt (fun c : ℝ => c^2*J) (Set.Ioi 0) 0 := by fun_prop
  have h1 : ∀ᶠ c in 𝓝[>] (0:ℝ), c^2*J<2 :=
    h.tendsto.eventually (gt_mem_nhds (by norm_num : (0:ℝ)^2*J<2))
  have hp : ∀ᶠ c in 𝓝[>] (0:ℝ), 0<c := self_mem_nhdsWithin
  exact (hp.and (h1.and ((beta_limit hJ).eventually (gt_mem_nhds hx)))).exists

theorem open_strip_iff (hJ : 100000 ≤ J) (R : ℂ → ℂ) :
    (∀ c : ℝ, 0<c → c^2*J<2 → ∀ s : ℂ, beta J c < s.re → s.re < 1 → R s=0) ↔
    (∀ s : ℂ, beta J 0 < s.re → s.re < 1 → R s=0) := by
  constructor
  · intro h s hs hu
    obtain ⟨c,hc,hw,ht⟩ := choose_width hJ hs
    exact h c hc hw s ht hu
  · intro h c hc _ s hs hu
    exact h s ((beta_strict hJ hc).trans hs) hu

theorem closed_strip_iff (hJ : 100000 ≤ J) (R : ℂ → ℂ) :
    (∀ c : ℝ, 0<c → c^2*J<2 → ∀ s : ℂ, beta J c ≤ s.re → s.re < 1 → R s=0) ↔
    (∀ s : ℂ, beta J 0 < s.re → s.re < 1 → R s=0) := by
  constructor
  · intro h
    exact (open_strip_iff hJ R).mp (fun c hc hw s hs => h c hc hw s hs.le)
  · intro h c hc _ s hs hu
    exact h s ((beta_strict hJ hc).trans_le hs) hu

#print axioms beta_range
#print axioms beta_zero
#print axioms beta_strict
#print axioms beta_limit
#print axioms choose_width
#print axioms open_strip_iff
#print axioms closed_strip_iff

end PrimeOrb.Placement
