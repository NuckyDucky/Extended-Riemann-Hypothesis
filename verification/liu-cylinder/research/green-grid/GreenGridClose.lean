import GreenGridAtoms

/-! Charge a whole finite set of removed primes, or all ordered pairs
of nearby primes. Work under the original scale, core and dilations. -/
noncomputable section
namespace GreenGrid.Direct
open Real Filter NumberField Finset FieldTarget FieldTarget.PrimePairs AxisSparse
open OAI.NumberTheory.ExtendedRiemannHypothesis.Primes
open scoped Classical
variable {K : Type} [Field K] [NumberField K] {q : ℕ} {P : ScaleParams}

def close (R : ℕ) (p r : Nat.Primes) : Prop :=
  p.val ≤ r.val+R ∧ r.val ≤ p.val+R

def nearSet (A : Finset Nat.Primes) (R : ℕ) (p : Nat.Primes) := A.filter (fun r => close R p r)

theorem count_near (A : Finset Nat.Primes) {R : ℕ} (hr : 0 < R) (p : Nat.Primes) :
    (nearSet A R p).card ≤ 3*R := by
  have h : (nearSet A R p).image (fun p : Nat.Primes => p.val) ⊆ Icc (p.val-R) (p.val+R) := by
    intro i hi
    obtain ⟨r,hr,rfl⟩ := mem_image.mp hi
    unfold nearSet at hr
    obtain ⟨h,h'⟩ := (mem_filter.mp hr).2
    exact mem_Icc.mpr ⟨by omega,h'⟩
  have hh := card_le_card h
  rw [card_image_of_injective _ (show Function.Injective (fun p : Nat.Primes => p.val) from Nat.Primes.coe_nat_injective),Nat.card_Icc] at hh
  omega

variable {s : Scale q P} {t : ℝ} (g : Gal(K/ℚ))

theorem count_all (ht : t ∈ s.H.carrier) :
    (active s t).card ≤ s.m^2*s.b^102 := by
  have h : (active s t).image (fun p : Nat.Primes => p.val) ⊆ Icc 1 (s.m^2*s.b^102) := by
    intro i hi
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hi
    exact mem_Icc.mpr ⟨p.property.pos,CylinderDet.core_upper s ht hp⟩
  have hh := card_le_card h
  rwa [card_image_of_injective _ (show Function.Injective (fun p : Nat.Primes => p.val) from Nat.Primes.coe_nat_injective),Nat.card_Icc,Nat.add_sub_cancel] at hh

theorem total_bound (hs : late s) (ht : t ∈ s.H.carrier) :
    (∑ p ∈ active s t, primeWeight g p) ≤ (s.b:ℝ)^6/12 := by
  have hb : 0 < (s.b:ℝ) := by exact_mod_cast s.b_pos
  have hm : 0 < (s.m:ℝ) := by exact_mod_cast s.m_pos
  have h : ((active s t).card:ℝ) ≤ (s.m:ℝ)^2*(s.b:ℝ)^102 := by exact_mod_cast count_all ht
  apply le_of_mul_le_mul_right _ (by positivity : 0 < 12*(s.m:ℝ)^2*(s.b:ℝ)^96)
  exact ((mass g hs ht (Subset.refl _)).trans h).trans_eq (by ring)

theorem removal (hs : late s) (ht : t ∈ s.H.carrier)
    {A : Finset Nat.Primes} (ha : A ⊆ active s t) (hmass : A.card ≤ 3*s.m*s.b^97) :
    (∑ p ∈ A, primeWeight g p) ≤ ((s.b:ℝ)/s.m)/4 := by
  have hb : 0 < (s.b:ℝ) := by exact_mod_cast s.b_pos
  have hm : 0 < (s.m:ℝ) := by exact_mod_cast s.m_pos
  have h : (A.card:ℝ) ≤ 3*s.m*(s.b:ℝ)^97 := by exact_mod_cast hmass
  apply le_of_mul_le_mul_right _ (by positivity : 0 < 12*(s.m:ℝ)^2*(s.b:ℝ)^96)
  exact ((mass g hs ht ha).trans h).trans_eq (by field_simp; ring)

theorem small_row (hs : late s) (ht : t ∈ s.H.carrier) (p : Nat.Primes) :
    (∑ r ∈ nearSet (active s t) (s.b^92) p, primeWeight g r) ≤
      1/(4*(s.m:ℝ)^2*(s.b:ℝ)^4) := by
  have hb : 0 < (s.b:ℝ) := by exact_mod_cast s.b_pos
  have hm : 0 < (s.m:ℝ) := by exact_mod_cast s.m_pos
  have h : ((nearSet (active s t) (s.b^92) p).card:ℝ) ≤ 3*(s.b:ℝ)^92 := by
    exact_mod_cast count_near (active s t) (pow_pos s.b_pos 92) p
  apply le_of_mul_le_mul_right _ (by positivity : 0 < 12*(s.m:ℝ)^2*(s.b:ℝ)^96)
  exact ((mass g hs ht (filter_subset _ _)).trans h).trans_eq (by field_simp; ring)

def closePairs (A : Finset Nat.Primes) (R : ℕ) (w : Nat.Primes → ℝ) :=
  ∑ p ∈ A, w p * ∑ r ∈ nearSet A R p, w r

theorem close_bound (hs : late s) (ht : t ∈ s.H.carrier) :
    closePairs (active s t) (s.b^92) (primeWeight g) ≤ ((s.b:ℝ)/s.m)^2/48 := by
  have hb : 0 < (s.b:ℝ) := by exact_mod_cast s.b_pos
  have hm : 0 < (s.m:ℝ) := by exact_mod_cast s.m_pos
  unfold closePairs
  refine (sum_le_sum (fun p _ => mul_le_mul_of_nonneg_left (small_row g hs ht p)
    (primeWeight_nonneg g p))).trans ?_
  rw [← sum_mul]
  exact (mul_le_mul_of_nonneg_right (total_bound g hs ht) (by positivity :
    0 ≤ 1/(4*(s.m:ℝ)^2*(s.b:ℝ)^4))).trans_eq (by field_simp; ring)

#print axioms count_near
#print axioms count_all
#print axioms total_bound
#print axioms removal
#print axioms small_row
#print axioms close_bound
end GreenGrid.Direct
