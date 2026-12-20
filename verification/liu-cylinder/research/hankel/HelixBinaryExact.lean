import HelixLocateFactors

/-! Direct recovery using only unsupplemented binary rows. -/
noncomputable section
namespace FieldTarget.CylinderThesis.Ellipse.Corners.Census
open Finset ArithmeticFunction
variable {N d m t : ℕ}


variable {ps : List ℕ} {ι : Type} [DecidableEq ι]

/-- At height twelve, rows hitting four or more axes need no extra turns.
First read the mass bands, then use a single nonzero color factor. -/
theorem binary_exact {F : Fin ps.length → Finset ι} (hi : independent ps)
    (hd : 2 ≤ ps.length) (hw : witnesses F)
    (hdense : ∀ l, 4 ≤ (switched (binaryPlan F l)).card) :
    separates ps 6 (binaryPlan F) := by
  intro f hf g hg he
  obtain ⟨x,a,u,hf,hu⟩ := bounded_trace hi (by decide) hf
  obtain ⟨y,b,v,hg,hv⟩ := bounded_trace hi (by decide) hg
  have hp (l : ι) :
      (∏ t ∈ switched (binaryPlan F l), x t) = ∏ t ∈ switched (binaryPlan F l), y t := by
    have e : f (binaryPlan F l) = g (binaryPlan F l) := congrFun he l
    have hrow (i : Fin ps.length) : binaryPlan F l i ≤ 1 := by
      unfold binaryPlan
      split <;> decide
    have hR : (16 : ℤ) ≤ 2^(switched (binaryPlan F l)).card :=
      pow_le_pow_right₀ (by decide : (1:ℤ) ≤ 2) (hdense l)
    have hb := reading_band hf hu hrow
    rw [e] at hb
    exact bands_disjoint hR hb (reading_band hg hv hrow)
  have hxy := recover_axes hd hw hf.1 hg.1 hp
  subst y
  have hpos : 0 < weight x := Nat.pos_of_dvd_of_pos hf.1 (by decide)
  have hab : a = b := mul_right_cancel₀ (show (weight x : ℤ) ≠ 0 by positivity)
    (hf.2.2.1.trans hg.2.2.1.symm)
  subst b
  obtain ⟨l,hl⟩ := ((binary_covers hd hw).covers (N:=6) (by decide)
    (by decide +kernel) (by decide +kernel)) x hf.1
  have eq : 3 * f (binaryPlan F l) = 3 * g (binaryPlan F l) := congrArg ((3:ℤ)*·) (congrFun he l)
  rw [hf.2.2.2,hg.2.2.2,level,level] at eq
  have huv : u = v := mul_left_cancel₀ hl (add_left_cancel eq)
  funext j
  apply mul_left_cancel₀ (show (3:ℤ) ≠ 0 by decide)
  rw [hf.2.2.2,hg.2.2.2,huv]

#print axioms binary_exact
end FieldTarget.CylinderThesis.Ellipse.Corners.Census
