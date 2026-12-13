import ParityCharacter

namespace CylinderBand.Twelve

open PrimeHorn FieldTarget FieldTarget.PrimePairs.ClassReadout
open SuperZetaResearch.Discriminant23SplitMass

noncomputable section

local instance (priority := 5000) (n : ℕ) : DecidableEq (ZMod n) := ZMod.decidableEq n
local instance (priority := 5000) (n : ℕ) : DecidableEq (Fin n) := instDecidableEqFin n
local instance : Fact (Nat.Prime 23) := ⟨by decide +kernel⟩

/-- The signed quaternion rows on the units modulo 12. -/
private def mod12Value (j : Fin 4) (a : ZMod 12) : ℤ :=
  match a.val with
  | 1 => 1
  | 5 => if j = 1 ∨ j = 3 then -1 else 1
  | 7 => if j = 2 ∨ j = 3 then -1 else 1
  | 11 => if j = 1 ∨ j = 2 then -1 else 1
  | _ => 0

private theorem mod12Value_mul :
    ∀ (j : Fin 4) (a b : ZMod 12), mod12Value j (a*b) = mod12Value j a * mod12Value j b := by
  decide +kernel

private theorem mod12Value_zero_of_not_coprime :
    ∀ (j : Fin 4) (a : ZMod 12), ¬ a.val.Coprime 12 → mod12Value j a = 0 := by
  decide +kernel

private theorem mod12Value_center :
    ∀ a : ZMod 12, a.val.Coprime 12 → mod12Value 0 a = 1 := by
  decide +kernel

private def mod12CharacterInt (j : Fin 4) : MulChar (ZMod 12) ℤ where
  toFun := mod12Value j
  map_one' := rfl
  map_mul' := mod12Value_mul j
  map_nonunit' a ha := mod12Value_zero_of_not_coprime j a (fun hc => ha (by
    rw [← ZMod.natCast_zmod_val a]
    exact (ZMod.isUnit_iff_coprime a.val 12).mpr hc))

def mod12Character (j : Fin 4) : DirichletCharacter ℂ 12 :=
  (mod12CharacterInt j).ringHomComp (Int.castRingHom ℂ)

theorem mod12Character_row (j : Fin 4) {p : ℕ} (hp : unit12 p) :
    ((signAxis j * Q (res (p%12)) j : ℝ) : ℂ) = mod12Character j (p : ZMod 12) := by
  change ((signAxis j * Q (res (p%12)) j : ℝ) : ℂ) =
    ((mod12Value j (p : ZMod 12) : ℤ) : ℂ)
  unfold mod12Value
  rw [ZMod.val_natCast]
  rcases hp with h|h|h|h <;> fin_cases j <;> norm_num [h, res, signAxis, Q]

theorem mod12Character_eq_one_iff (j : Fin 4) : mod12Character j = 1 ↔ j = 0 := by
  constructor
  · intro h
    have h5 := congrArg (fun χ : DirichletCharacter ℂ 12 => χ (5 : ZMod 12)) h
    have h7 := congrArg (fun χ : DirichletCharacter ℂ 12 => χ (7 : ZMod 12)) h
    have h5one : (1 : DirichletCharacter ℂ 12) (5 : ZMod 12) = 1 :=
      MulChar.one_apply ((ZMod.isUnit_iff_coprime 5 12).mpr (by decide +kernel))
    have h7one : (1 : DirichletCharacter ℂ 12) (7 : ZMod 12) = 1 :=
      MulChar.one_apply ((ZMod.isUnit_iff_coprime 7 12).mpr (by decide +kernel))
    rw [h5one] at h5
    rw [h7one] at h7
    change ((mod12Value j (5 : ZMod 12) : ℤ) : ℂ) = 1 at h5
    change ((mod12Value j (7 : ZMod 12) : ℤ) : ℂ) = 1 at h7
    have hv5 : (5 : ZMod 12).val = 5 := rfl
    have hv7 : (7 : ZMod 12).val = 7 := rfl
    fin_cases j
    · rfl
    · norm_num [mod12Value, hv5] at h5
    · norm_num [mod12Value, hv7] at h7
    · norm_num [mod12Value, hv5] at h5
  · rintro rfl
    apply DFunLike.ext _ _
    intro a
    by_cases ha : IsUnit a
    · have hc : a.val.Coprime 12 :=
        (ZMod.isUnit_iff_coprime a.val 12).mp (by simpa only [ZMod.natCast_zmod_val] using ha)
      rw [MulChar.one_apply ha]
      change ((mod12Value 0 a : ℤ) : ℂ) = 1
      rw [mod12Value_center a hc, Int.cast_one]
    · rw [MulChar.map_nonunit _ ha, MulChar.map_nonunit _ ha]

private theorem dvd276_12 : 12 ∣ 276 := by decide +kernel
private theorem dvd276_23 : 23 ∣ 276 := by decide +kernel

/-- The abelian trace columns at the common coprimality modulus. -/
def abelianCharacter (k : Idx) : DirichletCharacter ℂ 276 :=
  DirichletCharacter.changeLevel dvd276_12 (mod12Character k.1) *
  (if k.2 = 1 then DirichletCharacter.changeLevel dvd276_23 quadraticCharacter23 else 1)

private theorem changeLevel_natCast {n : ℕ} (χ : DirichletCharacter ℂ n) (hn : n ∣ 276)
    {p : ℕ} (hp : p.Coprime 276) :
    DirichletCharacter.changeLevel hn χ (p : ZMod 276) = χ (p : ZMod n) := by
  simpa only [Int.cast_natCast] using
    DirichletCharacter.changeLevel_eq_cast_of_dvd' χ hn (a := (p:ℤ))
      (Nat.isCoprime_iff_coprime.mpr hp)

private theorem quadraticCharacter23_at37 : quadraticCharacter23 (37 : ZMod 23) = -1 := by
  have htable : ∀ a : ZMod 23, (37 : ZMod 23) ≠ a*a := by decide +kernel
  have hs : ¬ IsSquare (37 : ZMod 23) := by
    rintro ⟨a, ha⟩
    exact htable a ha
  rw [quadraticCharacter23, MulChar.ringHomComp_apply, quadraticChar_neg_one_iff_not_isSquare.mpr hs]
  norm_num

theorem abelianCharacter_eq_one_iff (k : Idx) (hk : k.2 ≠ 2) :
    abelianCharacter k = 1 ↔ k = (0,0) := by
  rcases k with ⟨j,c⟩
  change c ≠ 2 at hk
  by_cases hc : c = 1
  · subst c
    have hn : abelianCharacter (j,1) ≠ 1 := by
      intro h
      have hh := congrArg (fun χ : DirichletCharacter ℂ 276 => χ (37 : ZMod 276)) h
      have h37 : Nat.Coprime 37 276 := by decide +kernel
      have h37one : (1 : DirichletCharacter ℂ 276) (37 : ZMod 276) = 1 :=
        MulChar.one_apply ((ZMod.isUnit_iff_coprime 37 276).mpr h37)
      rw [h37one] at hh
      simp only [abelianCharacter, ite_true, MulChar.mul_apply] at hh
      have hLift12 : DirichletCharacter.changeLevel dvd276_12 (mod12Character j) (37 : ZMod 276) =
          mod12Character j (37 : ZMod 12) := changeLevel_natCast _ _ h37
      have hLift23 : DirichletCharacter.changeLevel dvd276_23 quadraticCharacter23 (37 : ZMod 276) =
          quadraticCharacter23 (37 : ZMod 23) := changeLevel_natCast _ _ h37
      rw [hLift12, hLift23, quadraticCharacter23_at37] at hh
      have ht : ∀ j : Fin 4, mod12Value j (37 : ZMod 12) = 1 := by decide +kernel
      have hj : mod12Character j (37 : ZMod 12) = 1 := by
        change ((mod12Value j (37 : ZMod 12) : ℤ) : ℂ) = 1
        rw [ht, Int.cast_one]
      norm_num [hj] at hh
    have hp : (j, (1 : Fin 3)) ≠ ((0,0) : Idx) := by
      intro he
      have he' := congrArg (fun k : Idx => k.2.val) he
      change (1:ℕ) = 0 at he'
      omega
    exact iff_of_false hn hp
  · have hc₀ : c = 0 := by fin_cases c <;> first | rfl | contradiction
    subst c
    simp only [abelianCharacter, ite_eq_right hc,
      mul_one, DirichletCharacter.changeLevel_eq_one_iff,
      mod12Character_eq_one_iff, Prod.mk.injEq, and_true]

private theorem coprime276_of_sample {N p : ℕ} (hp : p ∈ sample N) : p.Coprime 276 := by
  obtain ⟨_, hprime, h23, hu⟩ := Finset.mem_filter.mp hp
  have h12 : (p%12).Coprime 12 := by
    rcases hu with h|h|h|h <;> rw [h] <;> decide +kernel
  have h12' : p.Coprime 12 := by
    change p.gcd 12 = 1
    rw [Nat.gcd_comm p 12, Nat.gcd_rec]
    exact h12
  have h23' : p.Coprime 23 := (hprime.coprime_iff_not_dvd).mpr (fun hd =>
    h23 ((Nat.prime_dvd_prime_iff_eq hprime (by decide +kernel : Nat.Prime 23)).mp hd))
  exact h12'.mul_right h23'

theorem abelianCharacter_apply (k : Idx) (hk : k.2 ≠ 2)
    (P : PlaceChoices) {N p : ℕ} (hp : p ∈ sample N) :
    ((signAxis k.1 * M (ix (paintAt P p)) k : ℝ) : ℂ) = abelianCharacter k (p : ZMod 276) := by
  rcases k with ⟨j,c⟩
  change c ≠ 2 at hk
  obtain ⟨_, hprime, h23, hu⟩ := Finset.mem_filter.mp hp
  have hcop := coprime276_of_sample hp
  have hproduct : signAxis j * M (ix (paintAt P p)) (j,c) =
      (signAxis j * Q (res (p%12)) j) * A (col (kindAt P p)) c := by
    simp only [M, Matrix.kroneckerMap_apply, ix, paintAt]
    ring
  change ((signAxis j * M (ix (paintAt P p)) (j,c) : ℝ) : ℂ) =
    abelianCharacter (j,c) (p : ZMod 276)
  rw [hproduct, Complex.ofReal_mul, mod12Character_row j hu]
  simp only [abelianCharacter, MulChar.mul_apply, changeLevel_natCast _ _ hcop]
  by_cases hc : c = 1
  · subst c
    rw [ite_eq_left rfl, parityCharacter_eq P hprime h23, changeLevel_natCast _ _ hcop]
  · have hc₀ : c = 0 := by fin_cases c <;> first | rfl | contradiction
    subst c
    have hA : A (col (kindAt P p)) 0 = 1 := by cases kindAt P p <;> rfl
    rw [hA, Complex.ofReal_one, ite_eq_right hc,
      MulChar.one_apply ((ZMod.isUnit_iff_coprime p 276).mpr hcop)]

/-- Each of the eight abelian columns has a single level-276 Dirichlet character. -/
theorem abelian_column (k : Idx) (hk : k.2 ≠ 2) :
    ∃ χ : DirichletCharacter ℂ 276, (χ = 1 ↔ k = (0,0)) ∧
      ∀ (P : PlaceChoices) (N p : ℕ), p ∈ sample N →
        ((signAxis k.1 * M (ix (paintAt P p)) k : ℝ) : ℂ) = χ (p : ZMod 276) :=
  ⟨abelianCharacter k, abelianCharacter_eq_one_iff k hk, fun P _ _ hp =>
    abelianCharacter_apply k hk P hp⟩

/-- The center column has unit reading at every sampled prime. -/
theorem abelian_column_zero (P : PlaceChoices) {N p : ℕ} (hp : p ∈ sample N) :
    ((signAxis 0 * M (ix (paintAt P p)) (0,0) : ℝ) : ℂ) = 1 := by
  have hk : ((0,0) : Idx).2 ≠ 2 := by decide +kernel
  rw [abelianCharacter_apply (0,0) hk P hp, (abelianCharacter_eq_one_iff (0,0) hk).mpr rfl,
    MulChar.one_apply ((ZMod.isUnit_iff_coprime p 276).mpr (coprime276_of_sample hp))]

end
end CylinderBand.Twelve

#print axioms CylinderBand.Twelve.mod12Character_row
#print axioms CylinderBand.Twelve.mod12Character_eq_one_iff
#print axioms CylinderBand.Twelve.abelianCharacter_eq_one_iff
#print axioms CylinderBand.Twelve.abelianCharacter_apply
#print axioms CylinderBand.Twelve.abelian_column
#print axioms CylinderBand.Twelve.abelian_column_zero

-- Lean prints the mangled internal names for the private helper proofs.
 #print axioms CylinderBand.Twelve.mod12Value_mul
 #print axioms CylinderBand.Twelve.mod12Value_zero_of_not_coprime
 #print axioms CylinderBand.Twelve.mod12Value_center
 #print axioms CylinderBand.Twelve.dvd276_12
 #print axioms CylinderBand.Twelve.dvd276_23
 #print axioms CylinderBand.Twelve.changeLevel_natCast
 #print axioms CylinderBand.Twelve.quadraticCharacter23_at37
 #print axioms CylinderBand.Twelve.coprime276_of_sample
