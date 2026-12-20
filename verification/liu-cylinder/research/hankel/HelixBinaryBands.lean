import HelixColorBound

/-! Reading the product under a binary visit. -/
noncomputable section
namespace FieldTarget.CylinderThesis.Ellipse.Corners.Census
open Finset ArithmeticFunction
variable {N d m t : ℕ}


/-- A prime dividing the product lies on at least one of the selected axes. -/
theorem prime_axis {p : ℕ} (hp : p.Prime) {s : Finset (Fin d)} {x : Fin d → ℕ}
    (h : p ∣ ∏ i ∈ s, x i) : ∃ i ∈ s, p ∣ x i := by
  induction s using Finset.induction_on with
  | empty => simp [hp.ne_one] at h
  | @insert i s hi ih =>
    rw [prod_insert hi] at h
    rcases hp.dvd_mul.mp h with ha|hb
    · exact ⟨i,mem_insert_self _ _,ha⟩
    · obtain ⟨j,hj,hp'⟩ := ih hb
      exact ⟨j,mem_insert_of_mem hj,hp'⟩

/-- The product two is special. The selected two is incremented to three
and the color vanishes exactly. -/
theorem chosen_two_quiet {x e : Fin d → ℕ} (h : (∏ i ∈ switched e, x i) = 2) :
    chi (weight (x+e)) = 0 := by
  obtain ⟨i,hi,hp⟩ := prime_axis (by decide : Nat.Prime 2) (x:=x) (s:=switched e)
    (dvd_of_eq h.symm)
  have hh := Nat.dvd_antisymm hp ((dvd_prod_of_mem x hi).trans (dvd_of_eq h))
  rw [chi_zero]
  have he : (x+e) i = 3 := by rw [Pi.add_apply,← hh,(mem_filter.mp hi).2]
  exact he ▸ dvd_prod_of_mem (x+e) (mem_univ i)

def inBand (R n : ℤ) (q : ℕ) : Prop :=
  ∃ (b : ℕ) (v : ℤ), massClass q b ∧ 3*n = R*b + v ∧
    (-24 ≤ v*q ∧ v*q ≤ 24) ∧ (q = 2 → v = 0)

/-- Sixteen is enough to separate the bands. Only the product is needed
for recovery, even where six has two possible mass coefficients. -/
theorem bands_disjoint {R n : ℤ} (hR : 16 ≤ R) {q t : ℕ}
    (hq : inBand R n q) (ht : inBand R n t) : q = t := by
  obtain ⟨b,v,hb,hv,h₀,h₂⟩ := hq
  obtain ⟨c,w,hc,hw,g₀,g₂⟩ := ht
  rcases hb with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;>
    rcases hc with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;>
      norm_num at * <;> omega

theorem reading_band {x e : Fin d → ℕ} {a u : ℤ} {f : Trace d}
    (hf : model 6 x a u f) (hu : |u| * (weight x : ℤ) ≤ 24) (he : ∀ i, e i ≤ 1) :
    inBand (2^(switched e).card) (f e) (∏ i ∈ switched e, x i) := by
  obtain ⟨b,hb,hb'⟩ := binary_mass hf.1 he
  have hp : 0 < weight x := Nat.pos_of_dvd_of_pos hf.1 (by decide)
  refine ⟨b,chi (weight (x+e))*u,hb,?_,?_,?_⟩
  · rw [hf.2.2.2 e,level]
    congr 1
    apply mul_right_cancel₀ (show (weight x : ℤ) ≠ 0 by positivity)
    have hx : a * (weight x : ℤ) = 12 := hf.2.2.1
    have hZ : 12 * (weight (x+e) : ℤ) = 2^(switched e).card * (weight x : ℤ) * b := by
      exact_mod_cast hb'
    linear_combination (↑(weight (x+e)) : ℤ) * hx + hZ
  · apply abs_le.mp
    rw [abs_mul,abs_of_nonneg (show (0 : ℤ) ≤ ↑(∏ i ∈ switched e, x i) by positivity)]
    exact shifted_bound hp hu e
  · intro h
    rw [chosen_two_quiet h,zero_mul]

#print axioms chosen_two_quiet
#print axioms bands_disjoint
#print axioms reading_band
end FieldTarget.CylinderThesis.Ellipse.Corners.Census
