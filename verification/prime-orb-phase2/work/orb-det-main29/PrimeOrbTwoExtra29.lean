import PrimeOrbCutWeights29
import PrimeOrbSmallFive29
import PrimeOrbFourWidth29
import PrimeOrbRowsJoined29

/-!
# Uniform separation through two columns beyond width

For widths 3 to 12 use exact rational expansion to transfer a separator
of any height back to height 33. At larger widths use the ordered split.
-/
noncomputable section
namespace PrimeOrb.TwoExtra
open Finset FieldTarget FieldTarget.CylinderTest FieldTarget.AxisTables
open OAI.NumberTheory.Transcendence.Tensor.Diagonal.Crossing
open PrimeOrb.Triangle
set_option maxHeartbeats 1500000
set_option maxRecDepth 5500
variable {w r : ℕ}

theorem all (hw : 3 ≤ w) (t : Fin (w+2) → Term w) (ht : ∀ i, Binary (t i)) :
    Separates 33 t := by
  by_cases large : 13 ≤ w
  · exact RowPeak.two_more large t ht
  have top : w ≤ 12 := by omega
  interval_cases w
  · exact SmallCut.at3 t ht
  · exact SmallCut.at4 t ht
  · exact SmallCut.at5 t ht
  · exact SmallCut.at6 t ht
  · exact SmallCut.at7 t ht
  · exact SmallCut.at8 t ht
  · exact SmallCut.at9 t ht
  · exact SmallCut.at10 t ht
  · exact SmallCut.at11 t ht
  · exact SmallCut.at12 t ht

theorem through (hw : 3 ≤ w) (t : Fin r → Term w) (ht : ∀ i, Binary (t i))
    (size : r ≤ w+2) : Separates 33 t := by
  by_cases h : r = w+2
  · subst r
    exact all hw t ht
  · exact up_to_next hw t ht (by omega)

theorem outside (hw : 3 ≤ w) (t : Fin r → Term w) (ht : ∀ i, Binary (t i))
    (size : r ≤ w+2) : ¬ Minor.Exact t :=
  fun h => Minor.exact_excludes t h 33 (through hw t ht size)

/-- Deletion now moves the common-ratio test up one column. -/
theorem next_ratio (hw : 3 ≤ w) (t : Fin (w+3) → Term w) (ht : ∀ i, Binary (t i))
    (bad : ¬ Separates 73 t) (p : Fin (w+3)) :
    ∃ f, detects 33 t p f ∧ ∀ g, masks 33 t p g →
      pairing f (read (t p)) * pairing g target = pairing g (read (t p)) * pairing f target := by
  obtain ⟨f,hf⟩ := Triangle.erase (r := w+2) t p
    (all hw _ (fun i => ht (p.succAbove i))) (by decide) bad
  exact ⟨f,hf,fun _ hg => rigid (by omega) t ht bad p hf.1 hg⟩

end PrimeOrb.TwoExtra
end
#print axioms PrimeOrb.TwoExtra.all
#print axioms PrimeOrb.TwoExtra.through
#print axioms PrimeOrb.TwoExtra.outside
#print axioms PrimeOrb.TwoExtra.next_ratio
