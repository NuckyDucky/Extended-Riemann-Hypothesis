import HelixCapacityPi

/-! From a list of gap lengths to a set of visits. -/
noncomputable section
namespace FieldTarget.CylinderThesis.Ellipse.Corners.Census
open Finset ArithmeticFunction
variable {N d m t : ℕ}


/-- Put a bar immediately after the stars in each of the first d gaps.
Positions are numbered from zero. -/
def barIndex (v : Fin d → ℕ) (i : Fin d) := i.val + ∑ j ∈ Iic i, v j

theorem barIndex_strict (v : Fin d → ℕ) : StrictMono (barIndex v) := by
  intro i j hij
  have hs : ∑ k ∈ Iic i, v k ≤ ∑ k ∈ Iic j, v k :=
    sum_le_sum_of_subset_of_nonneg (Iic_subset_Iic.mpr hij.le) (fun _ _ _ => Nat.zero_le _)
  exact Nat.add_lt_add_of_lt_of_le hij hs

theorem barIndex_injective : Function.Injective (barIndex (d:=d)) := by
  intro v w he
  funext i
  induction i using WellFoundedLT.induction with
  | ind i ih =>
    have hsum : (∑ j ∈ Iio i, v j) = ∑ j ∈ Iio i, w j :=
      sum_congr rfl (fun j hj => ih j (mem_Iio.mp hj))
    have hx := congrFun he i
    unfold barIndex at hx
    rw [← insert_Iio,sum_insert notMem_Iio_self,sum_insert notMem_Iio_self,hsum] at hx
    omega

/-- A weak composition with at most k stars gives d visits among d+k. -/
def barAt {k : ℕ} (v : Fin d → ℕ) (h : ∑ i, v i ≤ k) (i : Fin d) : Fin (d+k) :=
  ⟨barIndex v i,by
    have hx := le_trans (sum_le_sum_of_subset_of_nonneg (subset_univ (Iic i))
      (fun j _ _ => Nat.zero_le (v j))) h
    exact Nat.add_lt_add_of_lt_of_le i.isLt hx⟩

def barSet {k : ℕ} (v : Fin d → ℕ) (h : ∑ i, v i ≤ k) : Finset (Fin (d+k)) :=
  univ.image (barAt v h)

theorem barSet_card {k : ℕ} (v : Fin d → ℕ) (h : ∑ i, v i ≤ k) :
    (barSet v h).card = d := by
  have hm : StrictMono (barAt v h) := fun _ _ e => barIndex_strict v e
  rw [barSet,card_image_of_injective _ hm.injective,card_univ,Fintype.card_fin]

/-- Sorting reconstructs the individual bar positions, hence every gap. -/
theorem barSet_eq {k : ℕ} {v w : Fin d → ℕ} {hv : ∑ i, v i ≤ k} {hw : ∑ i, w i ≤ k}
    (h : barSet v hv = barSet w hw) : v = w := by
  have mem (z : Fin d → ℕ) (hz : ∑ i, z i ≤ k) (i : Fin d) :
      barAt z hz i ∈ barSet z hz := mem_image_of_mem _ (mem_univ _)
  have he : barAt v hv = barAt w hw := by
    have hc := barSet_card w hw
    have f : StrictMono (barAt v hv) := fun _ _ e => barIndex_strict v e
    have g : StrictMono (barAt w hw) := fun _ _ e => barIndex_strict w e
    exact (orderEmbOfFin_unique hc (fun i => h ▸ mem v hv i) f).trans
      (orderEmbOfFin_unique hc (mem w hw) g).symm
  exact barIndex_injective (funext fun i => congrArg Fin.val (congrFun he i))

#print axioms barIndex_strict
#print axioms barIndex_injective
#print axioms barSet_card
#print axioms barSet_eq
end FieldTarget.CylinderThesis.Ellipse.Corners.Census
