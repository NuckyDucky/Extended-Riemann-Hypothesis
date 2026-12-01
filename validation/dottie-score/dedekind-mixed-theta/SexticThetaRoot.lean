import PrimitiveThetaMinors

/-! The three scaled positive theta minors in the discriminant -23
frame are values of the derivative of X³-X-1. Their inverse and the
exception at three can be checked in the residue field itself. -/

namespace SuperZetaResearch.LiuComparison

open Matrix Polynomial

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

/-- The Fourier convention sends the second and third readings to the
third and second roots respectively. The formula uses the same u,v as
the archived positive frame at 193. -/
theorem sextic_theta_readings_are_derivatives (h3 : (3 : K) ≠ 0)
    {w a b c : K} (hw : w ^ 2 + w + 1 = 0) (hc : c = -a - b)
    (hp : a*b + b*c + c*a = -1) (hq : a*b*c = 1) :
    let u := ((w-1)*a + (w-w^2)*b)/3
    let v := ((w^2-1)*a + (w^2-w)*b)/3
    ∀ j : Fin 3, 3 * sexticPositiveRow w u v j = sexticRootCode (![a,c,b] j) := by
  let u := ((w-1)*a + (w-w^2)*b)/3
  let v := ((w^2-1)*a + (w^2-w)*b)/3
  have huv : 3 * (u*v) = 1 := (cubic_frame_products h3 hw hc hp hq).1
  have hw3 : w ^ 3 = 1 := by linear_combination (w - 1) * hw
  have hw4 : w ^ 4 = w := by linear_combination w * hw3
  obtain ⟨hA, hB⟩ := eigenvector_numerators_reconstruct a b hw
  have ha : a = -(u+v) := by dsimp [u,v]; field_simp [h3]; linear_combination -hA
  have hb : b = -(w*u+w^2*v) := by dsimp [u,v]; field_simp [h3]; linear_combination -hB
  have hh : c = -(w^2*u+w*v) := by
    rw [hc, ha, hb]
    linear_combination (u+v)*hw
  change ∀ j : Fin 3, 3 * sexticPositiveRow w u v j = sexticRootCode (![a,c,b] j)
  clear_value u v
  intro j
  have hscale (x : K) : 3 * (x / 3) = x := by field_simp
  rw [sextic_positive_row_value h3 hw huv, hscale]
  fin_cases j
  · change 1+3*u*u*w^0+3*v*v*w^0 = 3*a^2-1
    rw [ha]
    linear_combination -2 * huv
  · change 1+3*u*u*w^1+3*v*v*w^2 = 3*c^2-1
    rw [hh]
    linear_combination -2 * huv - 3*u^2*hw4 - 6*u*v*hw3
  · change 1+3*u*u*w^2+3*v*v*w^4 = 3*b^2-1
    rw [hw4, hb]
    linear_combination -2 * huv - 3*v^2*hw4 - 6*u*v*hw3

theorem sextic_root_code_at_three :
    (¬ ∃ x : ZMod 3, x^3-x-1=0) ∧
    (∀ n : ZMod 3, n^3-3*n^2-23=0 ↔ n=2) := by decide +kernel

theorem sextic_root_codes_at_101 :
    (∀ x : ZMod 101, x^3-x-1=0 ↔ x=20 ∨ x=89 ∨ x=93) ∧
    sexticRootCode (20 : ZMod 101) = 88 ∧ sexticRootCode (89 : ZMod 101) = 27 ∧
    sexticRootCode (93 : ZMod 101) = 90 := by decide +kernel

end Field

#print axioms sexticRootCode_map
#print axioms sexticRootCode_polynomial
#print axioms sexticRootCode_inverse_identity
#print axioms sexticRootCodeEquiv
#print axioms sexticRootCode_root_count
#print axioms sextic_theta_readings_are_derivatives
#print axioms sextic_root_code_at_three
#print axioms sextic_root_codes_at_101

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

theorem sextic_prime_score_from_theta_codes {p : ℕ} (hp : Nat.Prime p) (h23 : p ≠ 23) :
    relativeGoodPrimeScore (discriminant23QuadraticSubfield : Type) Discriminant23GaloisField p =
      2 * (1 - (sexticPrimeCodeCount p : ℝ)) * Real.log p := by
  rw [sexticPrimeCodeCount_eq_rootCount hp, discriminant23_relativeGoodPrimeScore_eq_cubic_roots hp h23]

#print axioms sexticPrimeCodeCount_eq_rootCount
#print axioms sextic_prime_score_from_theta_codes

end SuperZetaResearch.Discriminant23SplitMass
