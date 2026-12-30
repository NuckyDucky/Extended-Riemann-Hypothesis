import SieveExtra
open OrbMean30.Crossing
noncomputable section
namespace OrbBend30

/-- Cells-crossbound on the complete split-prime sum. The error term E is
converted to the two powers of m by cell_scale. -/
theorem cells_crossbound (split : ℕ → Prop) {x b δ d : ℝ}
    (hx : 4 ≤ x) (hd : 0 < δ) (hu : δ ≤ 1/2) (hd' : 1 ≤ d) :
    let t := Real.log x
    let F := fun u : ℝ => (fullU split (Real.exp u)-b*Real.exp u)/Real.sqrt x
    let v := fun u : ℝ => x/Real.exp u
    let A₀ := ∫ u in t..t+δ, F u
    let A₂ := ∫ u in t..t+δ, v u ^ 2 * F u
    let E := cellError x b δ
    |(∫ u in t..t+δ, (1-weight (d*v u))*F u)/Real.sqrt d| ≤
      4*(δ^3*|A₀| + 2*δ^4*E +
      (δ^2*|A₀-A₂| + 2*δ^3*|A₀| + 4*δ^4*E)/(Real.exp (-2)/6)) := by
  obtain ⟨P,hp,hP⟩ := support split x
  have hx0 : 0 < x := by linarith
  have he := Real.abs_exp_sub_one_sub_id_le (x := δ) (by rw [abs_of_pos hd]; linarith)
  have he' : Real.exp δ ≤ 2 := by nlinarith [(abs_le.mp he).2]
  let t := Real.log x
  let F := fun u : ℝ => (fullU split (Real.exp u)-b*Real.exp u)/Real.sqrt x
  let f := fun u : ℝ => (U P (Real.exp u)-b*Real.exp u)/Real.sqrt x
  have eqF : Set.EqOn F f (Set.uIcc t (t+δ)) := by
    rw [Set.uIcc_of_le (by linarith : t ≤ t+δ)]
    intro u hu'
    have hu'' := Real.exp_le_exp.mpr hu'.2
    unfold t at hu''
    rw [Real.exp_add,Real.exp_log hx0] at hu''
    have h := hu''.trans ((mul_le_mul_of_nonneg_left he' hx0.le).trans_eq (mul_comm x 2))
    unfold F f fullU
    rw [hP _ h]
  have eqm (w : ℝ → ℝ) : (∫ u in t..t+δ, w u*F u) = ∫ u in t..t+δ, w u*f u :=
    intervalIntegral.integral_congr (fun u hu' => congrArg (w u * ·) (eqF hu'))
  let v := fun u : ℝ => x/Real.exp u
  dsimp only
  have eq0 : (∫ u in t..t+δ, F u) = ∫ u in t..t+δ, f u := intervalIntegral.integral_congr eqF
  rw [eq0,eqm (fun u => v u^2),eqm (fun u => 1-weight (d*v u))]
  exact crossing_integrals (b := b) hx hd hu hd' hp
#print axioms cells_crossbound

end OrbBend30
