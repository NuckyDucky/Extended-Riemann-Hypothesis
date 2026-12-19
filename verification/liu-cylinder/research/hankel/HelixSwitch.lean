import HelixInitialLaw

/-! Compare the two signs on each grid. A positive product means agreement,
a negative product means a reversal, and a zero product is left out. -/
noncomputable section
namespace FieldTarget.CylinderThesis.Ellipse.Corners.Census
open Finset ArithmeticFunction
variable {N d m t : ℕ}

def pairedSet (ps : List ℕ) (N : ℕ) (P : ℤ → Prop) :=
  {g ∈ grids ps N | P (firstDiff g * color g)}

def paired (r : Mark d) : ℤ := atStart r * r.2

def pairedMarks (d N : ℕ) (P : ℤ → Prop) :=
  {r ∈ marks d N | P (paired r)}

def agreement (d N : ℕ) : ℤ :=
  ((pairedMarks d N (0 < ·)).ncard : ℤ) - (pairedMarks d N (· < 0)).ncard

theorem paired_draw {ps : List ℕ} (hi : independent ps) (hN : 0 < N)
    {r : Mark ps.length} (hr : r ∈ marks ps.length N) :
    firstDiff (draw N r) * color (draw N r) = paired r := by
  rw [first_draw hi hN hr,color_draw hi hN hr,paired]

theorem paired_count {ps : List ℕ} (hi : independent ps) (hN : 0 < N) (P : ℤ → Prop) :
    (pairedSet ps N P).ncard = (pairedMarks ps.length N P).ncard := by
  have he : pairedSet ps N P = draw N '' pairedMarks ps.length N P := by
    rw [pairedSet,grids_image hi hN]
    ext g
    constructor
    · rintro ⟨⟨r,hr,rfl⟩,hp⟩
      rw [paired_draw hi hN hr] at hp
      exact ⟨r,⟨hr,hp⟩,rfl⟩
    · rintro ⟨r,⟨hr,hp⟩,rfl⟩
      exact ⟨⟨r,hr,rfl⟩,by rwa [paired_draw hi hN hr]⟩
  rw [he]
  exact ((marks_injective hi hN).mono (show pairedMarks ps.length N P ⊆ marks ps.length N
    from fun _ h => h.1)).ncard_image

theorem agreement_read {ps : List ℕ} (hi : independent ps) (hN : 0 < N) :
    ((pairedSet ps N (0 < ·)).ncard : ℤ) - (pairedSet ps N (· < 0)).ncard =
      agreement ps.length N := by
  rw [paired_count hi hN,paired_count hi hN,agreement]

theorem paired_prepend (t : ℕ) (r : Mark d) :
    paired (prepend t r) = chi t * paired r := by
  rw [paired,first_prepend,mul_assoc,paired]
  rfl

theorem agreement_zero (hN : 0 < N) :
    agreement 0 N = ((N.divisors.filter fun t => ¬3 ∣ t).card : ℤ) := by
  have hz (r : Mark 0) : paired r = r.2 ^ 2 := by
    simp [paired,atStart,weight,chi,pow_two]
  have hp : pairedMarks 0 N (0 < ·) = subsetMarks 0 N (· ≠ 0) := by
    ext r
    simp only [pairedMarks,subsetMarks,Set.mem_ofPred_eq,hz,sq_pos_iff]
  have hn : pairedMarks 0 N (· < 0) = ∅ := by
    ext r
    simp [pairedMarks,hz,not_lt_of_ge (sq_nonneg r.2)]
  rw [agreement,hp,hn,tint_base hN (· ≠ 0) (by simp)
    (fun a z ha => by simp [ha.ne'])]
  simp [ne_eq,chi_zero]

#print axioms agreement_read
#print axioms agreement_zero
end FieldTarget.CylinderThesis.Ellipse.Corners.Census
