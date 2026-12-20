import HelixPaintedPlan

/-! Five possible mass coefficients at height twelve. -/
noncomputable section
namespace FieldTarget.CylinderThesis.Ellipse.Corners.Census
open Finset ArithmeticFunction
variable {N d m t : ℕ}


/-- The product under the selected axes and the scaled mass coefficient.
A selected product of six can be a single six or a separate two and three. -/
def massClass (q b : ℕ) : Prop :=
  (q = 1 ∧ b = 12) ∨ (q = 2 ∧ b = 9) ∨ (q = 3 ∧ b = 8) ∨
  (q = 6 ∧ b = 7) ∨ (q = 6 ∧ b = 6)

instance (q b : ℕ) : Decidable (massClass q b) := by
  unfold massClass
  infer_instance

theorem mass_step {p q b : ℕ} (h : massClass q b) (hp : p*q ∣ 6) :
    ∃ c, massClass (p*q) c ∧ (p+1)*b = 2*p*c := by
  have ht : ∀ p q : Fin 7, ∀ b : Fin 13, massClass q b → p.val*q.val ∣ 6 →
      ∃ c : Fin 13, massClass (p.val*q.val) c ∧ (p.val+1)*b.val = 2*p.val*c.val := by
    decide +kernel
  have hp' := Nat.le_of_dvd (by decide : 0 < 6) (dvd_trans (dvd_mul_right p q) hp)
  have hq : q < 7 := by unfold massClass at h;omega
  have hb : b < 13 := by unfold massClass at h;omega
  obtain ⟨c,hc⟩ := ht ⟨p,by omega⟩ ⟨q,hq⟩ ⟨b,hb⟩ h hp
  exact ⟨c.val,hc⟩

theorem mass_product {s : Finset (Fin d)} {x : Fin d → ℕ} (h : (∏ i ∈ s, x i) ∣ 6) :
    ∃ b, massClass (∏ i ∈ s, x i) b ∧
      12 * (∏ i ∈ s, (x i + 1)) = 2^s.card * (∏ i ∈ s, x i) * b := by
  induction s using Finset.induction_on with
  | empty => exact ⟨12,by simp [massClass]⟩
  | @insert i s hi ih =>
    rw [prod_insert hi] at h
    obtain ⟨b,hb,he⟩ := ih (dvd_trans (dvd_mul_left _ _) h)
    obtain ⟨c,hc,hc'⟩ := mass_step hb h
    rw [prod_insert hi,prod_insert hi,card_insert_of_notMem hi]
    refine ⟨c,hc,?_⟩
    calc
      _ = (x i+1) * (12 * ∏ j ∈ s, (x j + 1)) := by ring
      _ = (2^s.card * ∏ j ∈ s, x j) * ((x i+1)*b) := by rw [he];ring
      _ = _ := by rw [hc',pow_succ];ring

def switched (e : Fin d → ℕ) := univ.filter (fun i => e i = 1)

theorem switched_dvd (x e : Fin d → ℕ) : (∏ i ∈ switched e, x i) ∣ weight x :=
  ⟨∏ i ∈ (switched e)ᶜ, x i,(prod_mul_prod_compl (switched e) x).symm⟩

/-- For a binary visit the scaled mass depends only on the selected factors. -/
theorem binary_mass {x e : Fin d → ℕ} (hx : weight x ∣ 6) (he : ∀ i, e i ≤ 1) :
    ∃ b, massClass (∏ i ∈ switched e, x i) b ∧
      12 * weight (x+e) = 2^(switched e).card * weight x * b := by
  let s := switched e
  obtain ⟨b,hb,hb'⟩ := mass_product (dvd_trans (switched_dvd x e) hx)
  refine ⟨b,hb,?_⟩
  have hs : ∏ i ∈ s, (x+e) i = ∏ i ∈ s, (x i + 1) := by
    refine prod_congr rfl fun i hi => ?_
    rw [Pi.add_apply,(mem_filter.mp hi).2]
  have ht : ∏ i ∈ sᶜ, (x+e) i = ∏ i ∈ sᶜ, x i := by
    refine prod_congr rfl fun i hi => ?_
    have h0 : e i ≠ 1 := fun h => mem_compl.mp hi (mem_filter.mpr ⟨mem_univ _,h⟩)
    rw [Pi.add_apply,show e i = 0 by have := he i;omega,add_zero]
  unfold weight
  rw [← prod_mul_prod_compl s (x+e),← prod_mul_prod_compl s x,hs,ht,← mul_assoc,hb']
  dsimp only [s]
  ring

#print axioms mass_step
#print axioms mass_product
#print axioms binary_mass
end FieldTarget.CylinderThesis.Ellipse.Corners.Census
