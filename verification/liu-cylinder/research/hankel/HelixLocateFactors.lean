import HelixBinaryBands

/-! Recover which axis uses the factor 2 and which uses the factor 3. -/
noncomputable section
namespace FieldTarget.CylinderThesis.Ellipse.Corners.Census
open Finset ArithmeticFunction
variable {N d m t : ℕ}


/-- No prime can occur on two axes since the half-height is squarefree. -/
theorem factor_unique {x : Fin d → ℕ} (hx : weight x ∣ 6) {p : ℕ} (hs : ¬ p*p ∣ 6)
    {i j : Fin d} (hi : p ∣ x i) (hj : p ∣ x j) : i = j := by
  by_contra h
  have hp : (∏ l ∈ ({i,j} : Finset (Fin d)), x l) ∣ weight x :=
    ⟨_,(prod_mul_prod_compl {i,j} x).symm⟩
  rw [prod_pair h] at hp
  exact hs ((Nat.mul_dvd_mul hi hj).trans (hp.trans hx))

variable {ι : Type*} {F : Fin d → Finset ι} [DecidableEq ι]

theorem switched_binary (F : Fin d → Finset ι) (i : Fin d) (l : ι) :
    i ∈ switched (binaryPlan F l) ↔ l ∈ F i := by
  simp [switched,binaryPlan]

theorem locate_divisor (hd : 2 ≤ d) (hw : witnesses F)
    {x y : Fin d → ℕ} (hy : weight y ∣ 6)
    (he : ∀ l, (∏ t ∈ switched (binaryPlan F l), x t) = ∏ t ∈ switched (binaryPlan F l), y t)
    {p : ℕ} (hp : p.Prime) (hs : ¬p*p ∣ 6)
    {i : Fin d} (hi : p ∣ x i) : p ∣ y i := by
  have exclude (j : Fin d) (hne : i ≠ j) : ∃ t, p ∣ y t ∧ t ≠ j := by
    obtain ⟨l,hl,hn⟩ := hw i j hne
    have hdiv := hi.trans (dvd_prod_of_mem x ((switched_binary F i l).mpr hl))
    rw [he] at hdiv
    obtain ⟨t,ht,hyt⟩ := prime_axis hp hdiv
    exact ⟨t,hyt,fun e => hn ((switched_binary F j l).mp (e ▸ ht))⟩
  have hex : ∃ j, i ≠ j := by
    let a : Fin d := ⟨0,by omega⟩
    let b : Fin d := ⟨1,by omega⟩
    by_cases h : i = a
    · exact ⟨b,by rw [h];simp [a,b]⟩
    · exact ⟨a,h⟩
  obtain ⟨j,hj⟩ := hex
  obtain ⟨t,ht,_⟩ := exclude j hj
  by_cases hit : i = t
  · exact hit.symm ▸ ht
  obtain ⟨u,hu,hn⟩ := exclude t hit
  exact (hn (factor_unique hy hs hu ht)).elim

/-- The row products recover the entire tuple on any incomparable family. -/
theorem recover_axes (hd : 2 ≤ d) (hw : witnesses F)
    {x y : Fin d → ℕ} (hx : weight x ∣ 6) (hy : weight y ∣ 6)
    (he : ∀ l, (∏ t ∈ switched (binaryPlan F l), x t) = ∏ t ∈ switched (binaryPlan F l), y t) :
    x = y := by
  have table : ∀ r s : Fin 7, r.val ∣ 6 → s.val ∣ 6 →
      (2 ∣ r.val ↔ 2 ∣ s.val) → (3 ∣ r.val ↔ 3 ∣ s.val) → r.val = s.val := by decide +kernel
  funext i
  have h₁ : x i ∣ 6 := (dvd_prod_of_mem x (mem_univ i)).trans hx
  have h₂ : y i ∣ 6 := (dvd_prod_of_mem y (mem_univ i)).trans hy
  have d₁ := Nat.le_of_dvd (by decide : 0 < 6) h₁
  have d₂ := Nat.le_of_dvd (by decide : 0 < 6) h₂
  have hh (p : ℕ) (hp : p.Prime) (hs : ¬p*p ∣ 6) : p ∣ x i ↔ p ∣ y i :=
    ⟨locate_divisor hd hw hy he hp hs,
      locate_divisor hd hw hx (fun l => (he l).symm) hp hs⟩
  exact table ⟨x i,by omega⟩ ⟨y i,by omega⟩ h₁ h₂
    (hh 2 (by decide) (by decide)) (hh 3 (by decide) (by decide))

#print axioms factor_unique
#print axioms locate_divisor
#print axioms recover_axes
end FieldTarget.CylinderThesis.Ellipse.Corners.Census
