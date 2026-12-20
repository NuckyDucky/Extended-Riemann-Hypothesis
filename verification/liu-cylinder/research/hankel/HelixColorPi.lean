import HelixShades
import HelixPi

/-! One residual sign alone gives the binomial input to the original
Stirling limit. The other sign is twice the permanently equal class. -/
noncomputable section
namespace FieldTarget.CylinderThesis.Ellipse.Corners.Census
open Filter Topology Real SuperZeta MemeFrame

def negative (ps : List ℕ) := (shade ps (2*3^ps.length) (· < 0)).ncard
def positive (ps : List ℕ) := (shade ps (2*3^ps.length) (0 < ·)).ncard
def neutral (ps : List ℕ) := (shade ps (2*3^ps.length) (· = 0)).ncard

theorem negative_exact {ps : List ℕ} (hi : independent ps) :
    negative ps = ps.length.centralBinom := by
  rw [negative,negative_count hi,bin_diagonal]

theorem positive_exact {ps : List ℕ} (hi : independent ps) :
    positive ps = (ps.length+1)*negative ps := by
  rw [positive,positive_count hi,bin_diagonal,negative_exact hi]

theorem shade_balance {ps : List ℕ} (hi : independent ps) (hd : 0 < ps.length) :
    positive ps = 2*neutral ps ∧ negative ps = contrast ps := by
  rw [positive_exact hi,negative_exact hi,contrast_exact hi hd,neutral,
    zero_shade hi (by positivity),silent_diagonal hi hd]
  exact ⟨rfl,rfl⟩

theorem three_shades {ps : List ℕ} (hi : independent ps) (hl : ps.length = 3) :
    (positive ps,neutral ps,negative ps) = (80,40,20) := by
  have hp := positive_exact hi
  have hn := negative_exact hi
  have hz := (shade_balance hi (by omega)).1
  rw [hl] at hp hn
  rw [show Nat.centralBinom 3 = 20 by decide] at hn
  exact Prod.ext (by dsimp;omega) (Prod.ext (by dsimp;omega) hn)

theorem negative_pi {ps : List ℕ} (hi : independent ps) :
    piRead ps.length (negative ps) = binomialPi ps.length := by
  rw [negative_exact hi]
  rfl

theorem negative_tendsto (ps : ℕ → List ℕ) (hi : ∀ d, independent (ps d))
    (hl : ∀ d, (ps d).length = d) :
    Tendsto (fun d => piRead d (negative (ps d))) atTop (𝓝 π) := by
  refine count_to_pi _ ?_
  intro d _
  simpa only [hl] using negative_pi (hi d)

theorem other_shades_tendsto (ps : ℕ → List ℕ) (hi : ∀ d, independent (ps d))
    (hl : ∀ d, (ps d).length = d) :
    Tendsto (fun d => piRead d (positive (ps d) / ((d:ℝ)+1))) atTop (𝓝 π) ∧
    Tendsto (fun d => piRead d (2*neutral (ps d) / ((d:ℝ)+1))) atTop (𝓝 π) := by
  constructor
  · refine count_to_pi _ ?_
    intro d hd
    rw [positive_exact (hi d),Nat.cast_mul,Nat.cast_add,Nat.cast_one,hl,
      mul_div_cancel_left₀ _ (by positivity)]
    simpa only [hl] using negative_pi (hi d)
  · refine count_to_pi _ ?_
    intro d hd
    have hp : 0 < (ps d).length := by rwa [hl]
    rw [neutral,zero_shade (hi d) (by positivity)]
    simpa only [hl] using (both_pi (hi d) hp).2.1

#print axioms negative_exact
#print axioms shade_balance
#print axioms three_shades
#print axioms negative_tendsto
#print axioms other_shades_tendsto
end FieldTarget.CylinderThesis.Ellipse.Corners.Census
