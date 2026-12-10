import GaussianRelativeCutoffCells
import PrimeHornNormWitness

/-! From distinct roots and the historical fresh-prime deadline to divisors
of the arbitrary-field Step 3 quotient. Every size, coprimality and root
condition belongs to the witness; their existence is an arithmetic input. -/

namespace FieldTarget
open Finset NumberField Polynomial DyadicPrimeWindow ERH.ExternalResearch
open scoped NumberField

noncomputable section
variable (K : Type*) [Field K] [NumberField K]

/-- Keep all first-degree residue multiplicities in the actual quotient. -/
theorem backward_quotient_eq_residue_product (θ : 𝓞 K) (hθ : 0 < RingOfIntegers.exponent θ)
    {m : ℕ} (hm : 2 * RingOfIntegers.exponent θ ≤ m) (hm4 : 4 ≤ m) :
    factorialCellIndex (minpoly ℤ θ) m = primeCellProduct (fun p ↦ residueDegreeMass K p 1) m := by
  rw [factorialCellIndex_eq_primeCellProduct (minpoly.monic θ.isIntegral) hm4]
  unfold primeCellProduct
  apply prod_congr rfl
  intro p hp
  obtain ⟨hcell, hprime⟩ := mem_filter.mp hp
  obtain ⟨hupper, hlower⟩ := mem_filter.mp hcell
  have hpm := Nat.le_of_lt_succ (mem_range.mp hupper)
  have hgood : ¬ p ∣ RingOfIntegers.exponent θ := fun hd ↦ by
    have hle := Nat.le_of_dvd hθ hd
    omega
  exact congrArg (fun k : ℕ ↦ p ^ k)
    (residueDegreeMass_one_eq_factorialGcdRootCount K θ hprime hgood hpm).symm

theorem backward_weighted_divisor_of_residue_counts (θ : 𝓞 K) (hθ : 0 < RingOfIntegers.exponent θ)
    {m : ℕ} (hm : 2 * RingOfIntegers.exponent θ ≤ m) (hm4 : 4 ≤ m)
    (S : Finset ℕ) (r : ℕ → ℕ) (hS : S ⊆ (cellIndices m).filter Nat.Prime)
    (hr : ∀ p ∈ S, r p ≤ residueDegreeMass K p 1) :
    (∏ p ∈ S, p ^ r p) ∣ factorialCellIndex (minpoly ℤ θ) m := by
  rw [backward_quotient_eq_residue_product K θ hθ hm hm4, primeCellProduct]
  exact (prod_dvd_prod_of_dvd _ _ (fun p hp ↦ pow_dvd_pow p (hr p hp))).trans
    (prod_dvd_prod_of_subset _ _ _ hS)

/-- Distinct modular roots each buy one copy of a prime. -/
theorem backward_root_card_le_residue_mass (θ : 𝓞 K) {p : ℕ} (hp : p.Prime)
    (hgood : ¬ p ∣ RingOfIntegers.exponent θ) (T : Finset (ZMod p))
    (hT : ∀ a ∈ T, ((minpoly ℤ θ).map (Int.castRingHom (ZMod p))).IsRoot a) :
    T.card ≤ residueDegreeMass K p 1 := by
  let : Fact p.Prime := ⟨hp⟩
  rw [residueDegreeMass_one_eq_minpoly_roots K θ hgood]
  apply card_le_card
  intro a ha
  apply (@Multiset.mem_toFinset (ZMod p) (ZMod.decidableEq p) a _).mpr
  exact (mem_roots ((minpoly.monic θ.isIntegral).map _).ne_zero).mpr (hT a ha)

/-- Numbering several distinct roots at the same prime certifies that
prime to the corresponding power in the quotient index. -/
theorem backward_root_product_dvd_quotient (θ : 𝓞 K) (hθ : 0 < RingOfIntegers.exponent θ)
    {m : ℕ} (hm : 2 * RingOfIntegers.exponent θ ≤ m) (hm4 : 4 ≤ m)
    (S : Finset ℕ) (hS : S ⊆ (cellIndices m).filter Nat.Prime)
    (T : (p : ℕ) → Finset (ZMod p))
    (hT : ∀ p ∈ S, ∀ a ∈ T p, ((minpoly ℤ θ).map (Int.castRingHom (ZMod p))).IsRoot a) :
    (∏ p ∈ S, p ^ (T p).card) ∣ factorialCellIndex (minpoly ℤ θ) m := by
  apply backward_weighted_divisor_of_residue_counts K θ hθ hm hm4 S _ hS
  intro p hp
  obtain ⟨hcell, hprime⟩ := mem_filter.mp (hS hp)
  have hlate := (mem_filter.mp hcell).2
  have hgood : ¬ p ∣ RingOfIntegers.exponent θ := fun hdiv ↦ by
    have := Nat.le_of_dvd hθ hdiv
    omega
  exact backward_root_card_le_residue_mass K θ hprime hgood (T p) (hT p hp)

theorem backward_residue_mass_pos_of_eval_dvd (θ : 𝓞 K) {p : ℕ} (hp : p.Prime)
    (hgood : ¬ p ∣ RingOfIntegers.exponent θ) (t : ℤ) (hval : (p : ℤ) ∣ (minpoly ℤ θ).eval t) :
    0 < residueDegreeMass K p 1 := by
  have hroot : ((minpoly ℤ θ).map (Int.castRingHom (ZMod p))).IsRoot (t : ZMod p) := by
    change ((minpoly ℤ θ).map (Int.castRingHom (ZMod p))).eval ((Int.castRingHom (ZMod p)) t) = 0
    rw [eval_map_apply]
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr hval
  have h := backward_root_card_le_residue_mass K θ hp hgood {(t : ZMod p)}
    (fun a ha ↦ (mem_singleton.mp ha) ▸ hroot)
  have hpos : 1 ≤ residueDegreeMass K p 1 := by simpa using h
  omega

/-- A composite cofactor below the square of the next integer has a prime
divisor by m, even when the cofactor itself exceeds m. -/
theorem backward_minFac_by_square_deadline {d m : ℕ} (hd : 1 < d)
    (h : d ≤ m ∨ (¬ d.Prime ∧ d < (m + 1)^2)) : d.minFac ≤ m := by
  rcases h with hsmall | ⟨hc, hsquare⟩
  · exact (Nat.minFac_le (by omega)).trans hsmall
  · by_contra! hlate
    have he := Nat.pow_le_pow_left (Nat.succ_le_of_lt hlate) 2
    exact (not_lt_of_ge (he.trans (Nat.minFac_sq_le_self (by omega) hc))) hsquare

/-- Cofactors of actual minimal-polynomial values yield distinct primes in
the dyadic cell. Their product divides its quotient index. -/
theorem backward_norm_cofactors_supply_divisor (θ : 𝓞 K) (hθ : 0 < RingOfIntegers.exponent θ)
    {m j : ℕ} (hm : 2 * RingOfIntegers.exponent θ ≤ m) (hm4 : 4 ≤ m)
    (d : Fin j → ℕ) (t : Fin j → ℤ) (large : ∀ i, 1 < d i)
    (deadline : ∀ i, (d i).minFac ≤ m) (fresh : ∀ i, (d i).Coprime (m/2).factorial)
    (apart : ∀ i k, i ≠ k → (d i).Coprime (d k))
    (hval : ∀ i, (d i : ℤ) ∣ (minpoly ℤ θ).eval (t i)) :
    ∃ p : Fin j → ℕ, Function.Injective p ∧
      (∀ i, (p i).Prime ∧ p i ∣ d i ∧ m/2 < p i ∧ p i ≤ m) ∧
      (∏ i, p i) ∣ factorialCellIndex (minpoly ℤ θ) m := by
  have hf (i) : 1 < (d i).minFac := (Nat.minFac_prime (by have := large i; omega)).one_lt
  obtain ⟨p, hinj, hpr⟩ := PrimeHorn.fresh_divisors_by_deadline (fun i ↦ (d i).minFac) hf deadline
    (fun i ↦ (fresh i).coprime_dvd_left (Nat.minFac_dvd _))
    (fun i k hik ↦ ((apart i k hik).coprime_dvd_left (Nat.minFac_dvd _)).coprime_dvd_right (Nat.minFac_dvd _))
  have hd (i) := (hpr i).2.1.trans (Nat.minFac_dvd _)
  refine ⟨p, hinj, fun i ↦ ⟨(hpr i).1, hd i, (hpr i).2.2⟩, ?_⟩
  let S := univ.image p
  have hS : S ⊆ (cellIndices m).filter Nat.Prime := by
    intro q hq
    obtain ⟨i, _, rfl⟩ := mem_image.mp hq
    have hlow := (hpr i).2.2.1
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le (hpr i).2.2.2),
      by omega⟩, (hpr i).1⟩
  have hr (q : ℕ) (hq : q ∈ S) : 1 ≤ residueDegreeMass K q 1 := by
    obtain ⟨i, _, rfl⟩ := mem_image.mp hq
    have hgood : ¬ p i ∣ RingOfIntegers.exponent θ := fun hdiv ↦ by
      have hle := Nat.le_of_dvd hθ hdiv
      have hgt := (hpr i).2.2.1
      omega
    exact backward_residue_mass_pos_of_eval_dvd K θ (hpr i).1 hgood (t i)
      ((Int.natCast_dvd_natCast.mpr (hd i)).trans (hval i))
  have hdiv := backward_weighted_divisor_of_residue_counts K θ hθ hm hm4 S (fun _ ↦ 1) hS hr
  simpa only [S, pow_one, prod_image hinj.injOn] using hdiv

/-- A finite cofactor witness supplies the exact signed upper inequality
through the original quotient divisor interface. -/
theorem backward_cell_upper_of_norm_deadline (θ : 𝓞 K) (hθ : 0 < RingOfIntegers.exponent θ)
    {m j : ℕ} (hm : 2 * RingOfIntegers.exponent θ ≤ m) (hm4 : 4 ≤ m)
    (d : Fin j → ℕ) (t : Fin j → ℤ) (large : ∀ i, 1 < d i)
    (size : ∀ i, d i ≤ m ∨ (¬(d i).Prime ∧ d i < (m + 1)^2))
    (fresh : ∀ i, (d i).Coprime (m/2).factorial)
    (apart : ∀ i k, i ≠ k → (d i).Coprime (d k))
    (hval : ∀ i, (d i : ℤ) ∣ (minpoly ℤ θ).eval (t i)) (E : ℝ)
    (hlog : ((m-m/2 : ℕ) : ℝ) - E ≤ (j : ℝ) * Real.log ((m/2 + 1 : ℕ) : ℝ)) :
    signedPrefix (allFieldGaussianCoeff K) m - signedPrefix (allFieldGaussianCoeff K) (m/2) ≤ E := by
  obtain ⟨p, _, hp, hdiv⟩ := backward_norm_cofactors_supply_divisor K θ hθ hm hm4 d t large
    (fun i ↦ backward_minFac_by_square_deadline (large i) (size i)) fresh apart hval
  apply backward_cell_upper_of_index_divisor K θ hθ hm hm4 (prod_pos (fun i _ ↦ (hp i).1.pos)) hdiv E
  refine hlog.trans ?_
  rw [Nat.cast_prod, Real.log_prod (fun i _ ↦ Nat.cast_ne_zero.mpr (hp i).1.ne_zero)]
  calc
    _ = ∑ _i : Fin j, Real.log ((m/2 + 1 : ℕ) : ℝ) := by simp [nsmul_eq_mul]
    _ ≤ _ := sum_le_sum fun i _ ↦ Real.log_le_log (by positivity)
      (Nat.cast_le.mpr (Nat.succ_le_of_lt (hp i).2.2.1))

open scoped Classical in
/-- The squarefree product of the completely split primes in the cell. -/
def galoisSplitCellProduct (m : ℕ) : ℕ :=
  ∏ p ∈ ((cellIndices m).filter Nat.Prime).filter (rationalPrimeSplitsCompletely K), p

theorem backward_split_cell_product_squarefree (m : ℕ) :
    Squarefree (galoisSplitCellProduct K m) := by
  classical
  unfold galoisSplitCellProduct
  apply Finset.squarefree_prod_of_pairwise_isCoprime
  · intro p hp q hq hpq
    exact Nat.coprime_iff_isRelPrime.mp
      ((Nat.coprime_primes (mem_filter.mp (mem_filter.mp hp).1).2
        (mem_filter.mp (mem_filter.mp hq).1).2).mpr hpq)
  · intro p hp
    exact (mem_filter.mp (mem_filter.mp hp).1).2.squarefree

/-- In an unramified Galois cell the integer quotient cardinality is
the full field-degree power of its squarefree split-prime product. -/
theorem backward_galois_quotient_eq_split_power [IsGalois ℚ K]
    (θ : 𝓞 K) (hθ : 0 < RingOfIntegers.exponent θ) {m : ℕ}
    (hm : 2 * RingOfIntegers.exponent θ ≤ m) (hm4 : 4 ≤ m)
    (hD : 2 * (discr K).natAbs ≤ m) :
    factorialCellIndex (minpoly ℤ θ) m = (galoisSplitCellProduct K m) ^ Module.finrank ℚ K := by
  classical
  rw [backward_quotient_eq_residue_product K θ hθ hm hm4, primeCellProduct,
    galoisSplitCellProduct, ← Finset.prod_pow,
    Finset.prod_filter (s := (cellIndices m).filter Nat.Prime) (rationalPrimeSplitsCompletely K)]
  apply prod_congr rfl
  intro p hp
  obtain ⟨hc, hprime⟩ := mem_filter.mp hp
  have hlate := (mem_filter.mp hc).2
  have hdisc : ¬ (p : ℤ) ∣ discr K := by
    intro hd
    have hdNat : p ∣ (discr K).natAbs := by
      simpa only [Int.natAbs_natCast] using Int.natAbs_dvd_natAbs.mpr hd
    have hle := Nat.le_of_dvd (Int.natAbs_pos.mpr (discr_ne_zero K)) hdNat
    omega
  rw [residueDegreeMass_one_eq_splitDegree K hprime hdisc]
  split_ifs <;> simp

/-- A squarefree divisor obtained by any witness supplies its full degree
power to the same quotient. -/
theorem backward_galois_squarefree_divisor_power [IsGalois ℚ K]
    (θ : 𝓞 K) (hθ : 0 < RingOfIntegers.exponent θ) {m b : ℕ}
    (hm : 2 * RingOfIntegers.exponent θ ≤ m) (hm4 : 4 ≤ m)
    (hD : 2 * (discr K).natAbs ≤ m) (hb : Squarefree b)
    (hdiv : b ∣ factorialCellIndex (minpoly ℤ θ) m) :
    b ^ Module.finrank ℚ K ∣ factorialCellIndex (minpoly ℤ θ) m := by
  rw [backward_galois_quotient_eq_split_power K θ hθ hm hm4 hD] at hdiv ⊢
  exact pow_dvd_pow_of_dvd ((hb.dvd_pow_iff_dvd Module.finrank_pos.ne').mp hdiv) _

/-- The distinct primes produced by the historical norm witnesses already
certify one full degree power apiece. No additional modular roots are needed. -/
theorem backward_galois_norm_cofactors_supply_degree_power [IsGalois ℚ K]
    (θ : 𝓞 K) (hθ : 0 < RingOfIntegers.exponent θ) {m j : ℕ}
    (hm : 2 * RingOfIntegers.exponent θ ≤ m) (hm4 : 4 ≤ m)
    (hD : 2 * (discr K).natAbs ≤ m)
    (d : Fin j → ℕ) (t : Fin j → ℤ) (large : ∀ i, 1 < d i)
    (deadline : ∀ i, (d i).minFac ≤ m) (fresh : ∀ i, (d i).Coprime (m/2).factorial)
    (apart : ∀ i k, i ≠ k → (d i).Coprime (d k))
    (hval : ∀ i, (d i : ℤ) ∣ (minpoly ℤ θ).eval (t i)) :
    ∃ p : Fin j → ℕ, Function.Injective p ∧
      (∀ i, (p i).Prime ∧ p i ∣ d i ∧ m/2 < p i ∧ p i ≤ m) ∧
      (∏ i, p i) ^ Module.finrank ℚ K ∣ factorialCellIndex (minpoly ℤ θ) m := by
  obtain ⟨p, hinj, hp, hdiv⟩ :=
    backward_norm_cofactors_supply_divisor K θ hθ hm hm4 d t large deadline fresh apart hval
  refine ⟨p, hinj, hp, backward_galois_squarefree_divisor_power K θ hθ hm hm4 hD ?_ hdiv⟩
  apply Finset.squarefree_prod_of_pairwise_isCoprime
  · intro i _ k _ hik
    exact Nat.coprime_iff_isRelPrime.mp
      ((Nat.coprime_primes (hp i).1 (hp k).1).mpr (fun he ↦ hik (hinj he)))
  · exact fun i _ ↦ (hp i).1.squarefree

theorem backward_galois_cell_upper_of_squarefree_divisor [IsGalois ℚ K]
    (θ : 𝓞 K) (hθ : 0 < RingOfIntegers.exponent θ) {m b : ℕ}
    (hm : 2 * RingOfIntegers.exponent θ ≤ m) (hm4 : 4 ≤ m)
    (hD : 2 * (discr K).natAbs ≤ m) (hb : Squarefree b)
    (hdiv : b ∣ factorialCellIndex (minpoly ℤ θ) m) (E : ℝ)
    (hlog : ((m-m/2 : ℕ) : ℝ) - E ≤ (Module.finrank ℚ K : ℝ) * Real.log (b : ℝ)) :
    signedPrefix (allFieldGaussianCoeff K) m - signedPrefix (allFieldGaussianCoeff K) (m/2) ≤ E := by
  apply backward_cell_upper_of_index_divisor K θ hθ hm hm4 (pow_pos (Nat.pos_of_ne_zero hb.ne_zero) _)
    (backward_galois_squarefree_divisor_power K θ hθ hm hm4 hD hb hdiv) E
  simpa only [Nat.cast_pow, Real.log_pow] using hlog

end
end FieldTarget

#print axioms PrimeHorn.fresh_divisors_by_deadline
#print axioms FieldTarget.backward_quotient_eq_residue_product
#print axioms FieldTarget.backward_weighted_divisor_of_residue_counts
#print axioms FieldTarget.backward_root_card_le_residue_mass
#print axioms FieldTarget.backward_root_product_dvd_quotient
#print axioms FieldTarget.backward_residue_mass_pos_of_eval_dvd
#print axioms FieldTarget.backward_minFac_by_square_deadline
#print axioms FieldTarget.backward_norm_cofactors_supply_divisor
#print axioms FieldTarget.backward_cell_upper_of_norm_deadline
#print axioms FieldTarget.backward_split_cell_product_squarefree
#print axioms FieldTarget.backward_galois_quotient_eq_split_power
#print axioms FieldTarget.backward_galois_squarefree_divisor_power
#print axioms FieldTarget.backward_galois_norm_cofactors_supply_degree_power
#print axioms FieldTarget.backward_galois_cell_upper_of_squarefree_divisor
