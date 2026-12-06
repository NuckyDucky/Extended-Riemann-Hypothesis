import Discriminant23CutoffAudit

namespace SuperZetaResearch.LiuComparison


section RootCode

variable {R S : Type*} [CommRing R] [CommRing S]

def sexticRootCode (x : R) := 3 * x ^ 2 - 1

theorem sexticRootCode_map (φ : R →+* S) (x : R) :
    φ (sexticRootCode x) = sexticRootCode (φ x) := by
  simp [sexticRootCode, map_ofNat]

theorem sexticRootCode_polynomial {x : R} (hx : x ^ 3 - x - 1 = 0) :
    (sexticRootCode x)^3 - 3 * (sexticRootCode x)^2 - 23 = 0 := by
  unfold sexticRootCode
  linear_combination 27 * (x^3-x+1) * hx

theorem sexticRootCode_inverse_identity {x : R} (hx : x ^ 3 - x - 1 = 0) :
    x * (sexticRootCode x - 2) = 3 := by
  unfold sexticRootCode
  linear_combination 3 * hx

end RootCode

section Field

variable {K : Type*} [Field K]

/-- Bijection over the original field. In particular taking k=F_p
counts the roots defined over F_p without arranging them in an extension. -/
def sexticRootCodeEquiv (h3 : (3 : K) ≠ 0) :
    {x : K // x ^ 3 - x - 1 = 0} ≃ {n : K // n ^ 3 - 3 * n ^ 2 - 23 = 0} := by
  have hn {n : K} (h : n ^ 3 - 3 * n ^ 2 - 23 = 0) : n - 2 ≠ 0 := by
    intro he
    rw [sub_eq_zero.mp he] at h
    have hz : (3 : K)^3 = 0 := by linear_combination -h
    exact pow_ne_zero 3 h3 hz
  exact {
    toFun x := ⟨sexticRootCode x.val, sexticRootCode_polynomial x.property⟩
    invFun n := ⟨3 / (n.val-2), by
      field_simp [hn n.property]
      linear_combination -n.property⟩
    left_inv x := by
      apply Subtype.ext
      change 3 / (sexticRootCode x.val - 2) = x.val
      exact (div_eq_iff (hn (sexticRootCode_polynomial x.property))).mpr
        (sexticRootCode_inverse_identity x.property).symm
    right_inv n := by
      apply Subtype.ext
      change 3 * (3 / (n.val - 2))^2 - 1 = n.val
      field_simp [hn n.property]
      linear_combination -n.property }

theorem sexticRootCode_root_count (h3 : (3 : K) ≠ 0) :
    Nat.card {x : K // x ^ 3 - x - 1 = 0} =
    Nat.card {n : K // n ^ 3 - 3 * n ^ 2 - 23 = 0} :=
  Nat.card_congr (sexticRootCodeEquiv h3)

end Field
end SuperZetaResearch.LiuComparison

namespace SuperZetaResearch.Discriminant23SplitMass

open FieldTarget SuperZetaResearch.LiuComparison
open private cubicRootCount_eq_filter from Discriminant23CutoffAudit

/-- Counts the scaled theta codes in the prime field. Omitting the pole
2 makes the counting formula valid even at p=3. -/
noncomputable def sexticPrimeCodeCount (p : ℕ) : ℕ :=
  Nat.card {n : ZMod p // n^3 - 3*n^2 - 23 = 0 ∧ n ≠ 2}

theorem sexticPrimeCodeCount_eq_rootCount {p : ℕ} (hp : Nat.Prime p) :
    sexticPrimeCodeCount p = discriminant23CubicRootCount p := by
  by_cases h : p = 3
  · subst p
    rw [cubicRootCount_eq_filter Nat.prime_three, sexticPrimeCodeCount, Nat.card_eq_fintype_card,
      Fintype.card_subtype]
    decide +kernel
  let : Fact p.Prime := ⟨hp⟩
  let : NeZero p := ⟨hp.ne_zero⟩
  have h3 : (3 : ZMod p) ≠ 0 := by
    intro hz
    exact h ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_three).mp
      ((CharP.cast_eq_zero_iff (ZMod p) p 3).mp hz))
  have he {n : ZMod p} (hn : n^3 - 3*n^2 - 23 = 0) : n ≠ 2 := by
    rintro rfl
    have hz : (3 : ZMod p)^3 = 0 := by linear_combination -hn
    exact pow_ne_zero 3 h3 hz
  let e : {n : ZMod p // n^3 - 3*n^2 - 23 = 0 ∧ n ≠ 2} ≃
      {n : ZMod p // n^3 - 3*n^2 - 23 = 0} :=
    ⟨fun n ↦ ⟨n.val,n.property.1⟩, fun n ↦ ⟨n.val,n.property,he n.property⟩,
      fun _ ↦ rfl, fun _ ↦ rfl⟩
  rw [sexticPrimeCodeCount, Nat.card_congr e, ← sexticRootCode_root_count h3,
    Nat.card_eq_fintype_card, Fintype.card_subtype, cubicRootCount_eq_filter hp]

#print axioms sexticPrimeCodeCount_eq_rootCount

end SuperZetaResearch.Discriminant23SplitMass
