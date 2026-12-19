import HelixSingle

/-! Visibility on the whole grid. If the exponents are known, the chosen
corner is the least multiplier at which a hidden difference can appear. -/
noncomputable section
namespace FieldTarget.CylinderThesis.Ellipse.Corners
open Crossing Finset
variable {d : ℕ}

theorem factor_live (e : Fin d → ℕ) :
    factor e ≠ 0 ↔ ∀ i, e i % 3 ≠ 2 := by
  rw [factor, prod_ne_zero_iff]
  simp only [mem_univ, forall_const]
  apply forall_congr'
  intro i
  unfold wave
  split_ifs <;> omega

/-- The first visible corner is at most every visible offset in every coordinate. -/
theorem least_step (e k : Fin d → ℕ)
    (h : factor (fun i => e i + k i) ≠ 0) :
    ∀ i, step (chooseStep e) i ≤ k i := by
  intro i
  have hi := (factor_live _).mp h i
  by_cases he : e i % 3 = 2
  · simp only [step,chooseStep,he,decide_true,Bool.toNat_true]
    by_contra! hn
    rw [show k i = 0 by omega,add_zero] at hi
    exact hi he
  · simp [step,chooseStep,he]

theorem scale_dvd (ps : List ℕ) (e k : Fin ps.length → ℕ)
    (h : ∀ i, e i ≤ k i) : scale ps e ∣ scale ps k := by
  refine ⟨scale ps (fun i => k i-e i),?_⟩
  rw [← scale_add]
  exact congrArg (scale ps) (funext fun i => (Nat.add_sub_of_le (h i)).symm)

theorem scale_mono {ps : List ℕ} (hi : independent ps) (e k : Fin ps.length → ℕ)
    (h : ∀ i, e i ≤ k i) : scale ps e ≤ scale ps k :=
  Int.le_of_dvd (scale_positive hi k) (scale_dvd ps e k h)

/-- Equal initial masses and distinct initial signs. This equivalence covers
all offsets, including those beyond the first period. -/
theorem visible_iff {ps : List ℕ} (hi : independent ps) {a b : ℤ}
    (ha : free ps a) (hb : free ps b) (hm : mass a = mass b)
    (hd : diff a ≠ diff b) (e k : Fin ps.length → ℕ) :
    observe ps (scale ps e*a) k ≠ observe ps (scale ps e*b) k ↔
      ∀ i, (e i + k i) % 3 ≠ 2 := by
  obtain ⟨da,ma⟩ := after hi ha e k
  obtain ⟨db,mb⟩ := after hi hb e k
  rw [hm] at ma
  unfold observe
  rw [ne_eq,same_pair _ _ (ma.trans mb.symm),da,db,← factor_live (fun i => e i+k i)]
  constructor
  · exact fun h hzero => h (by rw [hzero,zero_mul,zero_mul])
  · exact fun hh heq => hd (mul_left_cancel₀ hh heq)

/-- The least separating multiplier divides every separating multiplier.
The proof gives an actual first visit. -/
theorem first_visible {ps : List ℕ} (hi : independent ps) {a b : ℤ}
    (ha : free ps a) (hb : free ps b) (hm : mass a = mass b)
    (hd : diff a ≠ diff b) (e : Fin ps.length → ℕ) :
    let distinct := fun k => observe ps (scale ps e*a) k ≠ observe ps (scale ps e*b) k
    let j := step (chooseStep e)
    distinct j ∧ ∀ k, distinct k → scale ps j ∣ scale ps k ∧ scale ps j ≤ scale ps k := by
  dsimp only
  constructor
  · apply (visible_iff hi ha hb hm hd e _).mpr
    apply (factor_live _).mp
    intro h
    have g := recover_sign e
    rw [h] at g
    norm_num at g
  · intro k hk
    have hl := (factor_live _).mpr ((visible_iff hi ha hb hm hd e k).mp hk)
    have h := least_step e k hl
    exact ⟨scale_dvd ps _ _ h,scale_mono hi _ _ h⟩

#print axioms visible_iff
#print axioms first_visible
end FieldTarget.CylinderThesis.Ellipse.Corners
