import SignedPrimePairMoon

/-! Three copies of the mirror normal and two complex coordinates for the
paint alone. Neither the cubic label nor the prime weight is rotated. -/
namespace FieldTarget.PrimePairs.TwistPaint
open PrimeHorn
open scoped Quaternion
noncomputable section

def normalN := ell
def normalM : ℍ[ℝ] := ⟨0,-(Real.sqrt 2/2),0,-(Real.sqrt 2/2)⟩
def normalO : ℍ[ℝ] := ⟨0,0,Real.sqrt 2/2,Real.sqrt 2/2⟩

theorem cycle_normals :
    paint turn normalN = normalM ∧ paint turn normalM = normalO ∧ paint turn normalO = normalN := by
  rw [recorded_turn]
  refine ⟨?_,?_,?_⟩ <;> apply Quaternion.ext <;>
    norm_num [paint,normalN,normalM,normalO,ell] <;> ring

theorem normals_sum : normalN + normalM + normalO = 0 := by
  apply Quaternion.ext <;> simp [normalN,ell,normalM,normalO]

theorem normals_squares :
    normalN^2 = -1 ∧ normalM^2 = -1 ∧ normalO^2 = -1 := by
  have h := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)
  refine ⟨ell_square,?_,?_⟩ <;> apply Quaternion.ext <;>
    simp [sq,normalM,normalO] <;> nlinarith only [h]

theorem normal_products :
    normalN * normalM = turn ∧ normalM * normalO = turn ∧ normalO * normalN = turn ∧
    normalM * normalN = star turn := by
  have h := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)
  rw [recorded_turn]
  refine ⟨?_,?_,?_,?_⟩ <;> apply Quaternion.ext <;>
    norm_num [normalN,ell,normalM,normalO] <;> nlinarith only [h]

def along (q : ℍ[ℝ]) : ℂ := ⟨q.re,(q.imI+q.imJ-q.imK)/Real.sqrt 3⟩
def across (q : ℍ[ℝ]) : ℂ := ⟨(q.imI-q.imJ)/Real.sqrt 2,-(q.imI+q.imJ+2*q.imK)/Real.sqrt 6⟩

theorem two_complex_recover (q r : ℍ[ℝ]) (ha : along q = along r) (hc : across q = across r) :
    q = r := by
  have hw := congrArg Complex.re ha
  have hx := congrArg Complex.im ha
  have hy := congrArg Complex.re hc
  have hz := congrArg Complex.im hc
  dsimp [along,across] at hw hx hy hz
  have h₁ := (div_left_inj' (show Real.sqrt 3 ≠ 0 by positivity)).mp hx
  have h₂ := (div_left_inj' (show Real.sqrt 2 ≠ 0 by positivity)).mp hy
  have h₃ := (div_left_inj' (show Real.sqrt 6 ≠ 0 by positivity)).mp hz
  apply Quaternion.ext <;> linarith

theorem along_score (q : ℍ[ℝ]) :
    upperRead q = (along q).re + Real.sqrt 3 * (along q).im := by
  rw [read_xyz]
  dsimp [along]
  rw [mul_div_cancel₀ _ (show Real.sqrt 3 ≠ 0 by positivity)]
  ring

def size2 (z : ℂ) : ℝ := z.re^2 + z.im^2

theorem two_energies (q : ℍ[ℝ]) :
    size2 (along q) = q.re^2 + (q.imI+q.imJ-q.imK)^2/3 ∧
    size2 (across q) = (q.imI-q.imJ)^2/2 + (q.imI+q.imJ+2*q.imK)^2/6 := by
  dsimp [size2,along,across]
  rw [div_pow,div_pow,div_pow,neg_sq,
    Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3),Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2),
    Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 6)]
  exact ⟨rfl,rfl⟩

theorem total_size (q : ℍ[ℝ]) :
    size2 (along q) + size2 (across q) = q.re^2+q.imI^2+q.imJ^2+q.imK^2 := by
  rw [(two_energies q).1,(two_energies q).2]
  ring

theorem axial_loss (q : ℍ[ℝ]) :
    4*size2 (along q) - (upperRead q)^2 = (3*q.re-q.imI-q.imJ+q.imK)^2 / 3 := by
  rw [(two_energies q).1,read_xyz]
  ring

theorem twist_energy (p : ℕ) (b : ℝ) :
    let q := twist p b
    if p%12 = 1 then size2 (along q) = 4*b^2 ∧ size2 (across q) = 0
    else size2 (along q) = 4*b^2/3 ∧ size2 (across q) = 8*b^2/3 := by
  dsimp only
  rw [(two_energies _).1,(two_energies _).2]
  simp only [twist]
  split_ifs <;> first | omega | (constructor <;> ring)

theorem aggregate_energy (a b c d : ℝ) :
    size2 (along (fourMass a b c d)) = 4*a^2+4*(b+c+d)^2/3 ∧
    size2 (across (fourMass a b c d)) = 4*(b^2+c^2+d^2)-4*(b+c+d)^2/3 := by
  rw [(two_energies _).1,(two_energies _).2]
  constructor <;> norm_num [fourMass,twist] <;> ring

theorem equal_real_paints :
    let q := fourMass 1 (Real.sqrt 3) 0 0
    size2 (along q) = 8 ∧ size2 (across q) = 8 := by
  dsimp only
  rw [(aggregate_energy _ _ _ _).1,(aggregate_energy _ _ _ _).2]
  have h := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)
  constructor <;> nlinarith only [h]

end
end FieldTarget.PrimePairs.TwistPaint

#print axioms FieldTarget.PrimePairs.TwistPaint.cycle_normals
#print axioms FieldTarget.PrimePairs.TwistPaint.normals_sum
#print axioms FieldTarget.PrimePairs.TwistPaint.normals_squares
#print axioms FieldTarget.PrimePairs.TwistPaint.normal_products
#print axioms FieldTarget.PrimePairs.TwistPaint.two_complex_recover
#print axioms FieldTarget.PrimePairs.TwistPaint.along_score
#print axioms FieldTarget.PrimePairs.TwistPaint.two_energies
#print axioms FieldTarget.PrimePairs.TwistPaint.total_size
#print axioms FieldTarget.PrimePairs.TwistPaint.axial_loss
#print axioms FieldTarget.PrimePairs.TwistPaint.twist_energy
#print axioms FieldTarget.PrimePairs.TwistPaint.aggregate_energy
#print axioms FieldTarget.PrimePairs.TwistPaint.equal_real_paints
