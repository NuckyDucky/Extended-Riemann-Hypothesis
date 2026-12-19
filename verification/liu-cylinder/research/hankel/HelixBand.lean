import HelixFold
import HelixTriple

/-! Select one absolute residual 2b. Its two sign counts are those of
the whole population on one fewer axis at half-height T = N / b. -/
noncomputable section
namespace FieldTarget.CylinderThesis.Ellipse.Corners.Census
variable {p b T : ℕ} {ps : List ℕ}

theorem band_count (hi : independent (p :: ps)) (hb : 0 < b) (ht : 0 < T)
    {e : ℤ} (he : e = 1 ∨ e = -1) :
    (shade (p :: ps) (b*T) (· = 2*(b:ℤ)*e)).ncard = (shade ps T (tone e)).ncard := by
  rw [shade_count hi (mul_pos hb ht),shade_count hi.2.2.2 ht,List.length_cons,
    ← fold_image he hb ht,(fold_inj he).ncard_image]

def populationAt (ps : List ℕ) (n : ℕ) (z : ℤ) := (shade ps n (· = z)).ncard

theorem band_plus (hi : independent (p :: ps)) (hb : 0 < b) (ht : 0 < T) :
    populationAt (p :: ps) (b*T) (2*b) = (shade ps T (0 < ·)).ncard := by
  have h : tone 1 = (0 < ·) := by funext z;simp [tone]
  simpa [populationAt,h] using band_count hi hb ht (e:=1) (Or.inl rfl)

theorem band_minus (hi : independent (p :: ps)) (hb : 0 < b) (ht : 0 < T) :
    populationAt (p :: ps) (b*T) (-(2*b)) = (shade ps T (· < 0)).ncard := by
  have h : tone (-1) = (· < 0) := by funext z;simp [tone]
  simpa [populationAt,h] using band_count hi hb ht (e:=-1) (Or.inr rfl)

theorem band_excess (hi : independent (p :: ps)) (hb : 0 < b) (ht : 0 < T) :
    (populationAt (p :: ps) (b*T) (2*b) : ℤ) -
      populationAt (p :: ps) (b*T) (-(2*b)) = excess ps.length T := by
  rw [band_plus hi hb ht,band_minus hi hb ht,excess_read hi.2.2.2 ht]

theorem band_advantage (hi : independent (p :: ps)) (hb : 0 < b) (ht : 0 < T)
    (hd : 0 < ps.length) :
    populationAt (p :: ps) (b*T) (-(2*b)) < populationAt (p :: ps) (b*T) (2*b) := by
  rw [band_plus hi hb ht,band_minus hi hb ht]
  exact positive_wins hi.2.2.2 hd ht

theorem one_axis_band (hi : independent [p]) (hb : 0 < b) (ht : 0 < T) :
    populationAt [p] (b*T) (-(2*b)) ≤ populationAt [p] (b*T) (2*b) ∧
    (populationAt [p] (b*T) (-(2*b)) = populationAt [p] (b*T) (2*b) ↔
      ∃ q ∈ T.primeFactors, q%3 = 2 ∧ Odd (T.factorization q)) := by
  have he := band_excess hi hb ht
  rw [List.length_nil] at he
  rw [← tie_iff ht]
  have h := base_nonneg ht
  omega

#print axioms band_count
#print axioms band_excess
#print axioms band_advantage
#print axioms one_axis_band
end FieldTarget.CylinderThesis.Ellipse.Corners.Census
