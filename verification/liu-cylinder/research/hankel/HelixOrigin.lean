import HelixReadSum
import HelixExcess

/-! The first reading retains the product of the three-phase turns.
Recovering the residual removes that product. -/
noncomputable section
namespace FieldTarget.CylinderThesis.Ellipse.Corners.Census
open Finset Crossing
variable {N d : ℕ}

def firstDiff (g : GridRead d) : ℤ := (g 0).1 - (g 0).2

def atStart (r : Mark d) : ℤ := chi (weight r.1) * r.2

theorem chi_prod {ι : Type*} (s : Finset ι) (x : ι → ℕ) :
    chi (∏ i ∈ s, x i) = ∏ i ∈ s, chi (x i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [chi]
  | @insert i s hi ih => rw [prod_insert hi,prod_insert hi,chi_mul,ih]

theorem first_draw {ps : List ℕ} (hi : independent ps) (hN : 0 < N) {r : Mark ps.length}
    (hr : r ∈ marks ps.length N) : firstDiff (draw N r) = atStart r := by
  obtain ⟨m,e,_,hf,hm,rfl⟩ := from_mark hi hN hr
  rw [draw_eq hi hf e hm]
  change diff (scale ps 0*(scale ps e*m)) = chi (weight (liftExp e)) * diff m
  rw [(after hi hf e 0).1]
  simp only [factor,weight,liftExp,Pi.zero_apply,add_zero,chi_prod,chi_succ]

theorem first_prepend (t : ℕ) (r : Mark d) :
    atStart (prepend t r) = chi t * atStart r := by
  have h : weight (prepend t r).1 = t * weight r.1 := by
    simp [weight,prepend,Fin.prod_univ_succ]
  rw [atStart,h,chi_mul,mul_assoc]
  rfl

def firstSet (ps : List ℕ) (N : ℕ) (P : ℤ → Prop) :=
  {g ∈ grids ps N | P (firstDiff g)}

def rawMarks (d N : ℕ) (P : ℤ → Prop) := {r ∈ marks d N | P (atStart r)}

theorem first_count {ps : List ℕ} (hi : independent ps) (hN : 0 < N) (P : ℤ → Prop) :
    (firstSet ps N P).ncard = (rawMarks ps.length N P).ncard := by
  have he : firstSet ps N P = draw N '' rawMarks ps.length N P := by
    rw [firstSet,grids_image hi hN]
    ext g
    constructor
    · rintro ⟨⟨r,hr,rfl⟩,hp⟩
      rw [first_draw hi hN hr] at hp
      exact ⟨r,⟨hr,hp⟩,rfl⟩
    · rintro ⟨r,⟨hr,hp⟩,rfl⟩
      exact ⟨⟨r,hr,rfl⟩,by rwa [first_draw hi hN hr]⟩
  rw [he]
  exact ((marks_injective hi hN).mono (show rawMarks ps.length N P ⊆ marks ps.length N
    from fun _ h => h.1)).ncard_image

#print axioms first_draw
#print axioms first_prepend
#print axioms first_count
end FieldTarget.CylinderThesis.Ellipse.Corners.Census
