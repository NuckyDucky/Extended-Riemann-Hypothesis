import SexticTrioExamples

namespace PrimeHorn.Triples
noncomputable section
open Finset FieldTarget DyadicPrimeWindow
open SuperZetaResearch.LiuComparison SuperZetaResearch.Discriminant23SplitMass

/-- A computable signed coefficient from cubic residue counts. -/
def integerWeight (p : ℕ) : ℤ :=
  if p.Prime ∧ p ≠ 23 then 1 - ((Flip829.codeHits p).card:ℤ) else 0

theorem integerWeight_actual (P : PlaceChoices) (p : ℕ) :
    signedPrimeCoefficient P p = (integerWeight p:ℝ) := by
  by_cases hp : p.Prime ∧ p ≠ 23
  · rw [coefficient_from_cubic P hp.1 hp.2,integerWeight,ite_eq_left hp]
    push_cast
    rfl
  · simp [signedPrimeCoefficient,integerWeight,hp]

/-- Every nonzero term of the actual prime box at x=180, in increasing order. -/
def activeAt180 :=
  (((List.range' 90 90).map fun p => (p,integerWeight p)).filter fun r => r.2 != 0)

theorem four_five_rows : activeAt180 =
    [(101,-2),(127,1),(131,1),(139,1),(151,1),(163,1),(167,-2),(173,-2),(179,1)] := by
  decide +kernel

theorem four_five_prefixes :
    (activeAt180.map Prod.snd).scanl (·+·) 0 = [0,-2,-1,0,1,2,3,1,-1,0] := by
  rw [four_five_rows]
  decide

theorem four_five_counts :
    ((activeAt180.take 4).map Prod.snd).sum = 1 ∧
    ((activeAt180.drop 4).map Prod.snd).sum = -1 := by
  rw [four_five_rows]
  decide

private theorem actual_integer_weight (p : ℕ) :
    discriminant23PrimeLogWeight p = (integerWeight p:ℝ)*Real.log p := by
  let P : PlaceChoices := fun _ hp => chooseSexticPlaces hp
  rw [← signedPrimeCoefficient_mul_log P,integerWeight_actual]

/-- The entire dyadic box has zero unweighted count and positive log weight. -/
theorem entire_box_at_180 :
    window discriminant23PrimeLogWeight 180 =
      Real.log ((10188433133761:ℝ)/8514671476081) ∧
      0 < Real.log ((10188433133761:ℝ)/8514671476081) := by
  constructor
  · rw [dyadicWindow_eq_prefix_difference _ (by norm_num : 0 < (180:ℝ))]
    norm_num only [Nat.ceil_ofNat, Nat.reduceSub, Nat.reduceDiv, Nat.reduceAdd]
    have split := sum_range_add discriminant23PrimeLogWeight 90 90
    change (∑ p ∈ range (90+90), discriminant23PrimeLogWeight p) -
      (∑ p ∈ range 90, discriminant23PrimeLogWeight p) = _
    rw [split, add_sub_cancel_left]
    let f (r : ℕ × ℤ) := (r.2:ℝ)*Real.log r.1
    have keep (l : List (ℕ × ℤ)) :
        ((l.filter fun r => r.2 != 0).map f).sum = (l.map f).sum := by
      induction l with
      | nil => rfl
      | cons r l ih =>
        by_cases h : r.2=0
        · simp [h,ih,f]
        · simp [h,ih]
    have rows : (activeAt180.map f).sum = ∑ p ∈ range 90, discriminant23PrimeLogWeight (90+p) := by
      unfold activeAt180
      rw [keep]
      simp only [List.map_map,Function.comp_def,f,← actual_integer_weight]
      rw [List.range'_eq_map_range, List.map_map]
      change ((List.range 90).map (fun p => discriminant23PrimeLogWeight (90+1*p))).sum = _
      have sumList (n : ℕ) : ((List.range n).map (fun p => discriminant23PrimeLogWeight (90+p))).sum =
          ∑ p ∈ range n, discriminant23PrimeLogWeight (90+p) := by
        induction n with
        | zero => simp
        | succ n ih => simp [List.range_succ, sum_range_succ, ih]
      simpa using sumList 90
    rw [← rows, four_five_rows]
    change _ = Real.log ((10188433133761:ℝ)/8514671476081)
    rw [show (10188433133761:ℝ)=127*131*139*151*163*179 by norm_num,
      show (8514671476081:ℝ)=101*101*167*167*173*173 by norm_num, Real.log_div (by norm_num) (by norm_num)]
    repeat' rw [Real.log_mul (by norm_num) (by norm_num)]
    simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,f]
    push_cast
    ring
  · exact Real.log_pos (by norm_num)

end
end PrimeHorn.Triples
#print axioms PrimeHorn.Triples.integerWeight_actual
#print axioms PrimeHorn.Triples.four_five_rows
#print axioms PrimeHorn.Triples.four_five_prefixes
#print axioms PrimeHorn.Triples.four_five_counts
#print axioms PrimeHorn.Triples.entire_box_at_180
