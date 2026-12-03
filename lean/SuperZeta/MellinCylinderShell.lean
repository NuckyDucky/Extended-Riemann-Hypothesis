import SuperZeta.MellinCylinderRotation
import SuperZeta.CylinderWindowStability
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

namespace SuperZeta.MellinCylinderRotation
noncomputable section
open Set Complex CylinderPhase Filter
open scoped Topology

private theorem unit_circle_chord (a b : ℝ) :
    ‖Complex.exp ((a:ℂ)*I) - Complex.exp ((b:ℂ)*I)‖ ≤ |a-b| := by
  let f : ℝ → ℂ := fun t => Complex.exp ((t:ℂ)*I)
  have hd (t : ℝ) : HasDerivAt f (Complex.exp ((t:ℂ)*I)*I) t := by
    simpa [f] using (((hasDerivAt_id (t:ℂ)).mul_const I).cexp).comp_ofReal
  have h := Convex.norm_image_sub_le_of_norm_deriv_le
    (s := (Set.univ : Set ℝ)) (𝕜 := ℝ) (f := f)
    (fun t _ => (hd t).differentiableAt)
    (C := 1) (fun t _ => by rw [(hd t).deriv]; simp [Complex.norm_exp, Complex.mul_re])
    (convex_univ : Convex ℝ (Set.univ : Set ℝ)) (Set.mem_univ b) (Set.mem_univ a)
  simpa [f, Real.norm_eq_abs] using h

theorem turn_chord (a b h : ℝ) :
    ‖turn a h - turn b h‖ ≤ (2*|h|)*|a-b| := by
  calc
    ‖turn a h - turn b h‖ ≤ |(-2*h*a)-(-2*h*b)| := unit_circle_chord _ _
    _ = (2*|h|)*|a-b| := by rw [← mul_sub, abs_mul, abs_mul]; norm_num

/-- Project the recovered root's unit rotation onto the prime's own phase. -/
def rootMark (h : ℝ) (p : ℕ) : ℝ :=
  projection (Real.log p) h (logRadius (nearestRank p))

theorem root_mark_error (h : ℝ) (p : ℕ) (hp : Real.pi < (p:ℝ)) :
    |rootMark h p-1| ≤ (2*|h|)*(Real.pi/((p:ℝ)-Real.pi)) := by
  let a := logRadius (nearestRank p) - Real.log p
  have re : (turn a h).re = rootMark h p := by
    simpa [a, rootMark, projection, relative_turn] using
      relative_turn_re (logRadius (nearestRank p)) (Real.log p) h
  have zero : turn 0 h = 1 := by simp [turn]
  calc _ = |(turn a h - turn 0 h).re| := by rw [zero, Complex.sub_re, re, Complex.one_re]
       _ ≤ ‖turn a h - turn 0 h‖ := Complex.abs_re_le_norm _
       _ ≤ (2*|h|)*|a-0| := turn_chord ..
       _ ≤ _ := by rw [sub_zero]; exact mul_le_mul_of_nonneg_left (nearest_root_bound p hp) (by positivity)

/-- Integrating through any later endpoint preserves the smaller signed
volume up to a remainder depending only on the starting cutoff and h. -/
theorem root_window_stability (P : Finset ℕ) (b : ℕ → ℝ) (h U V : ℝ)
    (hb : ∀ p ∈ P, |b p| ≤ 2*Real.log p) (hl : 4*Real.pi ≤ Real.exp U) (hle : U ≤ V) :
    |CylinderWindowStability.smaller (CylinderWindowStability.score P (fun p => b p*rootMark h p)) U V -
      CylinderWindowStability.smaller (CylinderWindowStability.score P b) U V| ≤
      32*Real.pi*|h| * (U+2)*Real.exp (-(1/2:ℝ)*U) :=
  CylinderWindowStability.window_stability P b (rootMark h) h U V hb (fun p _ => root_mark_error h p) hl hle

/-- Total absolute error when each atom keeps its real coefficient and its
normalization, and uses the phase of its nearest recovered quartet. -/
theorem shell_phase_error (N : ℕ) (hN : 2*Real.pi ≤ (N:ℝ)) (P : Finset ℕ)
    (hs : P ⊆ Finset.Ico N (2*N)) (c : ℕ → ℝ) (hc : ∀ p ∈ P, |c p| ≤ 2) (h : ℝ) :
    (∑ p ∈ P, (|c p| * Real.log p / Real.sqrt p) *
      ‖turn (Real.log p) h - turn (logRadius (nearestRank p)) h‖) ≤
      8*Real.pi*|h| * Real.log (2*(N:ℝ))/Real.sqrt N := by
  have hπ := Real.pi_pos
  have npos : 0 < (N:ℝ) := by linarith
  have hsqrt := Real.sqrt_pos.2 npos
  have hlog : 0 ≤ Real.log (2*(N:ℝ)) := Real.log_nonneg (by linarith [Real.pi_gt_three])
  let W := 2*Real.log (2*(N:ℝ))/Real.sqrt N
  let E := 4*Real.pi*|h|/(N:ℝ)
  have wpos : 0 ≤ W := by dsimp [W]; positivity
  have epos : 0 ≤ E := by dsimp [E]; positivity
  have atom (p : ℕ) (hp : p ∈ P) :
      (|c p| * Real.log p / Real.sqrt p) *
      ‖turn (Real.log p) h - turn (logRadius (nearestRank p)) h‖ ≤ W*E := by
    obtain ⟨lo, hi⟩ := Finset.mem_Ico.mp (hs hp)
    have lo' : (N:ℝ) ≤ p := by exact_mod_cast lo
    have hi' : (p:ℝ) ≤ 2*(N:ℝ) := by exact_mod_cast hi.le
    have ppos := npos.trans_le lo'
    have logpos : 0 ≤ Real.log p := Real.log_nonneg (by linarith [Real.pi_gt_three])
    have weight : |c p| * Real.log p / Real.sqrt p ≤ W := by
      calc _ ≤ (2*Real.log (2*(N:ℝ))) / Real.sqrt p :=
               div_le_div_of_nonneg_right
                 (mul_le_mul (hc p hp) (Real.log_le_log ppos hi') logpos (by norm_num))
                 (Real.sqrt_nonneg _)
           _ ≤ W := div_le_div_of_nonneg_left (by positivity) hsqrt (Real.sqrt_le_sqrt lo')
    have near := nearest_root_bound (p:ℝ) (by linarith)
    have eps : Real.pi / ((p:ℝ)-Real.pi) ≤ 2*Real.pi/(N:ℝ) := by
      calc _ ≤ Real.pi / ((N:ℝ)/2) :=
                div_le_div_of_nonneg_left hπ.le (half_pos npos) (by linarith)
           _ = _ := by ring
    have phase : ‖turn (Real.log p) h - turn (logRadius (nearestRank p)) h‖ ≤ E := by
      calc _ ≤ (2*|h|)*|Real.log p-logRadius (nearestRank p)| := turn_chord ..
           _ ≤ (2*|h|)*(2*Real.pi/(N:ℝ)) := by
                 rw [abs_sub_comm]; exact mul_le_mul_of_nonneg_left (near.trans eps) (by positivity)
           _ = E := by dsimp [E]; ring
    exact mul_le_mul weight phase (norm_nonneg _) wpos
  have hcard : (P.card:ℝ) ≤ N := by
    have h := Finset.card_le_card hs
    rw [Nat.card_Ico] at h
    exact_mod_cast (show P.card ≤ N by omega)
  calc _ ≤ ∑ _p ∈ P, W*E := Finset.sum_le_sum atom
       _ = (P.card:ℝ)*(W*E) := by simp
       _ ≤ (N:ℝ)*(W*E) := mul_le_mul_of_nonneg_right hcard (mul_nonneg wpos epos)
       _ = _ := by dsimp [W,E]; field_simp [npos.ne', hsqrt.ne']; ring

end
end SuperZeta.MellinCylinderRotation
#print axioms SuperZeta.MellinCylinderRotation.turn_chord
#print axioms SuperZeta.MellinCylinderRotation.root_mark_error
#print axioms SuperZeta.MellinCylinderRotation.root_window_stability
#print axioms SuperZeta.MellinCylinderRotation.shell_phase_error
