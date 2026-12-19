import HelixSplitCount
import MemeStirling

/-! Recover the original binomial approximation to π by counting grids
with weights +1 for visible color and −2 for permanent agreement. -/
noncomputable section
namespace FieldTarget.CylinderThesis.Ellipse.Corners.Census
open Filter Topology Real SuperZeta MemeFrame

def contrast (ps : List ℕ) : ℕ :=
  (active ps (2*3^ps.length)).ncard - 2*(silent ps (2*3^ps.length)).ncard

theorem contrast_exact {ps : List ℕ} (hi : independent ps) (hd : 0 < ps.length) :
    contrast ps = ps.length.centralBinom := by
  rw [contrast,uncolored_weight hi hd,Nat.add_sub_cancel_left]

def piRead (d : ℕ) (c : ℝ) := 1 / ((d:ℝ) * (c / 4^d)^2)

theorem contrast_pi {ps : List ℕ} (hi : independent ps) (hd : 0 < ps.length) :
    piRead ps.length (contrast ps) = binomialPi ps.length := by
  rw [contrast_exact hi hd]
  rfl

theorem both_pi {ps : List ℕ} (hi : independent ps) (hd : 0 < ps.length) :
    let d := ps.length
    let n := 2*3^d
    piRead d ((active ps n).ncard / ((d:ℝ)+2)) = binomialPi d ∧
    piRead d (2*(silent ps n).ncard / ((d:ℝ)+1)) = binomialPi d ∧
    piRead d (2*(grids ps n).ncard / (3*(d:ℝ)+5)) = binomialPi d := by
  dsimp only
  have h (a b : ℕ) (hb : 0 < b) (he : 2*a = b * ps.length.centralBinom) :
      2*(a:ℝ)/(b:ℝ) = ps.length.centralBinom := by
    rw [div_eq_iff (by positivity : (b:ℝ) ≠ 0),mul_comm (ps.length.centralBinom:ℝ)]
    exact_mod_cast he
  have hs := h _ _ (by omega) (silent_diagonal hi hd)
  have hg := h _ _ (by omega) (grid_diagonal hi hd)
  push_cast at hs hg
  rw [hs,hg,active_diagonal hi,Nat.cast_mul,Nat.cast_add,Nat.cast_ofNat,
    mul_div_cancel_left₀ _ (by positivity)]
  exact ⟨rfl,rfl,rfl⟩

theorem count_to_pi (c : ℕ → ℝ) (hc : ∀ d, 0 < d → piRead d (c d) = binomialPi d) :
    Tendsto (fun d => piRead d (c d)) atTop (𝓝 π) := by
  apply binomialPi_tendsto.congr'
  exact (eventually_gt_atTop 0).mono fun d hd => (hc d hd).symm

theorem contrast_tendsto (ps : ℕ → List ℕ) (hi : ∀ d, independent (ps d))
    (hl : ∀ d, (ps d).length = d) :
    Tendsto (fun d => piRead d (contrast (ps d))) atTop (𝓝 π) := by
  refine count_to_pi _ ?_
  intro d hd
  simpa only [hl] using contrast_pi (hi d) (by rwa [hl])

theorem grids_tendsto (ps : ℕ → List ℕ) (hi : ∀ d, independent (ps d))
    (hl : ∀ d, (ps d).length = d) :
    Tendsto (fun d => piRead d (2*(grids (ps d) (2*3^d)).ncard / (3*(d:ℝ)+5))) atTop (𝓝 π) := by
  refine count_to_pi _ ?_
  intro d hd
  simpa only [hl] using (both_pi (hi d) (by rwa [hl])).2.2

theorem contrast_exists (K : ℕ → ℕ) :
    ∃ ps : ℕ → List ℕ, (∀ d, (ps d).length = d) ∧ (∀ d, independent (ps d)) ∧
      (∀ d, ∀ p ∈ ps d, K d < p) ∧
      Tendsto (fun d => piRead d (contrast (ps d))) atTop (𝓝 π) := by
  choose ps hp using fun d => supply d (K d)
  exact ⟨ps,fun d => (hp d).1,fun d => (hp d).2.1,fun d => (hp d).2.2,
    contrast_tendsto ps (fun d => (hp d).2.1) (fun d => (hp d).1)⟩

#print axioms contrast_exact
#print axioms both_pi
#print axioms contrast_tendsto
#print axioms grids_tendsto
#print axioms contrast_exists
end FieldTarget.CylinderThesis.Ellipse.Corners.Census
