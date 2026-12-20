import HelixPhaseInformation

/-! An entire residue class can be read at one chosen location. -/
noncomputable section
namespace FieldTarget.CylinderThesis.Ellipse.Corners.Census
open Finset ArithmeticFunction
variable {N d m t : ℕ}


variable {ps : List ℕ}

theorem phase_two (hi : independent ps) (hn : 0 < N)
    (e : Fin ps.length → ℕ) {f g : Trace ps.length}
    (hf : f ∈ allTraces ps N) (hg : g ∈ allTraces ps N)
    (z : Fin ps.length → ℕ) (i : Fin ps.length) (r s : ℕ)
    (hr : phase e f (Function.update z i r) = phase e g (Function.update z i r))
    (hs : phase e f (Function.update z i s) = phase e g (Function.update z i s)) :
    r = s ∨ phase e f z = phase e g z := by
  obtain ⟨_,_,_,ha⟩ := trace_model hi hn hf
  obtain ⟨_,_,_,hb⟩ := trace_model hi hn hg
  obtain ⟨a,b,h⟩ := phase_affine ha e z i
  obtain ⟨p,q,k⟩ := phase_affine hb e z i
  have A := congrArg ((3:ℤ) * ·) hr
  have B := congrArg ((3:ℤ) * ·) hs
  rw [h,k] at A B
  have he := affine_two A B (z i)
  rw [← h,← k,Function.update_eq_self] at he
  exact he.imp_right (mul_left_cancel₀ (by decide : (3:ℤ) ≠ 0))

/-- Select one location in an arbitrary phase. Equality at the selected
location has exactly the same force as agreement on the entire phase. -/
theorem select_phase (hi : independent ps) (hn : 0 < N) (e : Fin ps.length → ℕ) :
    ∃ z, (∀ i, z i ≤ (phase e '' allTraces ps N).ncard.choose 2) ∧
      ∀ f ∈ allTraces ps N, ∀ g ∈ allTraces ps N,
      f (e+turns z) = g (e+turns z) → phase e f = phase e g := by
  have hf := (traces_finite hi hn).image (phase e)
  have eq : Set.InjOn id (phase e '' allTraces ps N) := fun _ _ _ _ h => h
  have hline : ∀ f ∈ phase e '' allTraces ps N, ∀ g ∈ phase e '' allTraces ps N,
      ∀ z i r s, f (Function.update z i r) = g (Function.update z i r) →
        f (Function.update z i s) = g (Function.update z i s) → r = s ∨ f z = g z := by
    rintro _ ⟨f,hf',rfl⟩ _ ⟨g,hg',rfl⟩
    exact phase_two hi hn e hf' hg'
  obtain ⟨z,hz,inj⟩ := choose_sample hf id eq hline
  exact ⟨z,hz,fun f h g i hfg => inj ⟨f,h,rfl⟩ ⟨g,i,rfl⟩ hfg⟩

/-- Shift each multiple of three by one. Leave the other coordinates alone. -/
def adjust (x : Fin d → ℕ) (i : Fin d) := if 3 ∣ x i then 1 else 0

theorem adjust_small (x : Fin d → ℕ) (i : Fin d) : adjust x i ≤ 1 := by
  unfold adjust
  split <;> decide

theorem adjust_nonzero (x : Fin d → ℕ) : chi (weight (x+adjust x)) ≠ 0 := by
  unfold weight
  rw [chi_prod]
  apply prod_ne_zero_iff.mpr
  intro i _
  rw [Ne,chi_zero,Pi.add_apply,adjust]
  split <;> omega

#print axioms phase_two
#print axioms select_phase
#print axioms adjust_nonzero
end FieldTarget.CylinderThesis.Ellipse.Corners.Census
