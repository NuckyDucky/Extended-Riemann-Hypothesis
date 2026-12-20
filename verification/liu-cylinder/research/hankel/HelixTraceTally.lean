import HelixLabelOverlap

/-! Count distinct functions observed without the ellipse label. -/
noncomputable section
namespace FieldTarget.CylinderThesis.Ellipse.Corners.Census
open Finset ArithmeticFunction
variable {N d m t : ℕ}


theorem label_tally (d : ℕ) (hm : 0 < m) :
    (allLabels d m).ncard + (commonLabels d m).ncard =
      2 * (assignments (d+2) m).ncard := by
  have h := (assignment_count (d+2) hm).1
  unfold allLabels commonLabels
  rw [Set.ncard_union_add_ncard_inter _ _ (h.image _) (h.image _),
    Set.ncard_image_of_injective _ (liftA_inj d),
    Set.ncard_image_of_injective _ (liftB_inj d),two_mul]

theorem label_tally_even (d m : ℕ) :
    (commonLabels d (2*m)).ncard = (assignments (d+2) m).ncard := by
  rw [common_even,Set.ncard_image_of_injective _ ((liftA_inj d).comp (liftB_inj d))]

theorem label_tally_odd (d : ℕ) (hm : ¬2 ∣ m) : (commonLabels d m).ncard = 0 := by
  rw [common_odd d hm,Set.ncard_empty]

/-- All lifted labels belong to the visible population at twice the height. -/
theorem in_double {x : Fin (d+2) → ℕ} (hx : x ∈ allLabels d m) :
    x ∈ assignments (d+2) (2*m) := by
  rcases hx with ⟨v,hv,rfl⟩|⟨v,hv,rfl⟩
  · exact liftA_mem hv
  · exact liftB_mem hv

/-- Count functions on the full grid. Either ellipse can furnish the function. -/
def traces (d k m : ℕ) :=
  (oneTrace k m true '' assignments (d+2) m) ∪
    (oneTrace k m false '' assignments (d+2) m)

def doubled (f : (Fin d → ℕ) → ℤ) := fun j => 2 * f j

theorem doubled_inj (d : ℕ) : Function.Injective (doubled (d:=d)) := by
  intro f g h
  funext j
  exact mul_left_cancel₀ (show (2:ℤ) ≠ 0 by decide) (congrFun h j)

variable {ps : List ℕ}

theorem trace_image (hi : independent ps) (k : ℕ) (hm : 0 < m) (h3 : ¬3 ∣ m) :
    doubled '' traces ps.length k m =
      oneTrace k (2*m) true '' allLabels ps.length m := by
  have he {v : Fin (ps.length+2) → ℕ} (hv : v ∈ assignments (ps.length+2) m) (a : Bool) :
      oneTrace k (2*m) true (liftLabel a v) = doubled (oneTrace k m a v) :=
    funext (lift_trace hi k hm h3 hv a)
  ext x
  constructor
  · rintro ⟨f,hf,rfl⟩
    rcases hf with ⟨v,hv,rfl⟩|⟨v,hv,rfl⟩
    · exact ⟨liftA v,Or.inl ⟨v,hv,rfl⟩,he hv true⟩
    · exact ⟨liftB v,Or.inr ⟨v,hv,rfl⟩,he hv false⟩
  · rintro ⟨u,hu,rfl⟩
    rcases hu with ⟨v,hv,rfl⟩|⟨v,hv,rfl⟩
    · exact ⟨oneTrace k m true v,Or.inl ⟨v,hv,rfl⟩,(he hv true).symm⟩
    · exact ⟨oneTrace k m false v,Or.inr ⟨v,hv,rfl⟩,(he hv false).symm⟩

theorem trace_tally (hi : independent ps) (k : ℕ) (hm : 0 < m) (h3 : ¬3 ∣ m) :
    (traces ps.length k m).ncard = (allLabels ps.length m).ncard := by
  have hj : Set.InjOn (oneTrace k (2*m) true) (allLabels ps.length m) := by
    intro u hu v hv he
    apply liftA_inj ps.length
    exact (same_trace_iff hi k (by positivity : 0 < 2*m) (twice_coprime h3)
      (in_double hu) (in_double hv) true true).mp he
  rw [← Set.ncard_image_of_injective _ (doubled_inj ps.length),
      trace_image hi k hm h3,hj.ncard_image]

#print axioms label_tally
#print axioms label_tally_even
#print axioms label_tally_odd
#print axioms in_double
#print axioms doubled_inj
#print axioms trace_image
#print axioms trace_tally
end FieldTarget.CylinderThesis.Ellipse.Corners.Census
