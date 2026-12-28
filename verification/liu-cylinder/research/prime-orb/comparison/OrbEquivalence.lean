import OrbDigits

/-!
# Equivalence of the three four-site obstructions

Each face has only linearly many binary positions, even after
the hypothetical rule chooses its height constant. A slightly
smaller exponential count pays for all four expansions.
-/
noncomputable section
namespace PrimeOrb.Digits
open Finset Filter FieldTarget FieldTarget.CylinderTest FieldTarget.AxisTables
open OAI.NumberTheory.Transcendence.Tensor.Diagonal Crossing
open scoped Classical
set_option maxHeartbeats 1450000
set_option maxRecDepth 6000

variable {C B D w r : ℕ}

theorem count (hD : 0 < D) (B : ℕ) :
    ∀ᶠ w : ℕ in atTop, 2^(w/(D+1)) * (B*w+1)^4 ≤ 2^(w/D) := by
  let L := 4*D*(D+1)
  have hL : 0 < L := by unfold L; positivity
  filter_upwards [Patch.eventually_exp B 1 L hL] with w hb
  have e : 4*D*(w/L) ≤ w/(D+1) := by
    apply (Nat.le_div_iff_mul_le (by omega : 0 < D+1)).mpr
    rw [mul_right_comm]
    exact Nat.mul_div_le w L
  have u := Nat.mul_div_le w (D+1)
  calc
    _ ≤ 2^(w/(D+1)) * (2^(w/L))^4 :=
      Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hb _)
    _ ≤ _ := by
      rw [← pow_mul,← pow_add]
      apply Nat.pow_le_pow_right (by decide)
      apply (Nat.le_div_iff_mul_le hD).mpr
      nlinarith only [e,u]

/-- Arbitrary real coefficients and all legal mixed widths. -/
theorem no_offer (hw : 0 < w) (tests : Tests C D w)
    (t : Fin r → Term w) (ht : ∀ i, (t i).Small B)
    (bound : r * (B*w+1)^4 ≤ 2^(w/D)) (b : Fin r → ℝ) :
    ¬ ∀ x : Quad w, ∃ z : ℤ, |(target x:ℝ) - ∑ j, b j * (CylinderTest.read (t j) x:ℝ) -
      2^((C+4)*w) * (z:ℝ)| ≤ (2^((C+4)*w):ℝ)⁻¹ := by
  intro h
  obtain ⟨f,hf,hz,ne⟩ := lift tests t ht bound
  exact ne (Parity.sharp hw f hf (fun j => CylinderTest.read (t j)) b hz h)

theorem no_crossing (sep : Separation) : NoCrossing := by
  obtain ⟨C,D,hD,h⟩ := sep
  constructor
  intro rule
  obtain ⟨B,late⟩ := rule (C+4) (D+1) (by omega)
  obtain ⟨w,ok,hw,cost,pack⟩ :=
    (h.and_eventually ((eventually_gt_atTop 0).and ((count hD B).and late))).exists
  obtain ⟨r,t,hr,ht,offer⟩ := pack
  apply no_offer hw ok t ht ((Nat.mul_le_mul_right _ hr).trans cost) (fun j => (2:ℝ)^(t j).e)
  rintro ⟨⟨a,b⟩,c,d⟩
  simpa only [target,CylinderTest.read,Int.cast_ite,Int.cast_one,Int.cast_zero] using offer a b c d

theorem equiv : Separation ↔ NoCrossing :=
  ⟨no_crossing,fun nc => of_block (RootedPrice.obstruction nc)⟩

theorem fit_equiv : RootedPrice.Obstruction ↔ NoCrossing :=
  equivalence.symm.trans equiv

end PrimeOrb.Digits
end
#print axioms PrimeOrb.Digits.count
#print axioms PrimeOrb.Digits.no_offer
#print axioms PrimeOrb.Digits.no_crossing
#print axioms PrimeOrb.Digits.equiv
#print axioms PrimeOrb.Digits.fit_equiv
