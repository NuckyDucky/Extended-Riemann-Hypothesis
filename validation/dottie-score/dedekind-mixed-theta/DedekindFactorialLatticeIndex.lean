import DedekindPrimeAreaFinite
import DedekindDyadicSquarefree
import PolynomialQuotientCount
import Mathlib.Algebra.Polynomial.Splits

/-! A single quotient cardinality for the factorial product on each dyadic
cutoff cell. The extra polynomial removes multiplicity at repeated roots. -/

namespace FieldTarget

open ArtinPrimitiveRootsConjecture NumberField DyadicPrimeWindow Finset Polynomial
open scoped NumberField

noncomputable section

private theorem natDegree_squarefree_cell_gcd {f : ℤ[X]} (hf : f.Monic) {m p : ℕ}
    [Fact p.Prime] (hm : 4 ≤ m) (hp : p ∈ (cellIndices m).filter Nat.Prime) :
    (gcd ((cellSquarefreePolynomial m).map (Int.castRingHom (ZMod p)))
        (gcd (f.map (Int.castRingHom (ZMod p)))
          ((fallingRemainder f m).map (Int.castRingHom (ZMod p))))).natDegree =
      factorialGcdRootCount f m p := by
  classical
  let z := Int.castRingHom (ZMod p)
  let H := (cellSquarefreePolynomial m).map z
  let R := (fallingRemainder f m).map z
  let g := gcd (f.map z) R
  let G := gcd H g
  let F : ℤ[X] := ∏ j ∈ range m, (X - C (j : ℤ))
  have hg : g ≠ 0 := gcd_ne_zero_of_left (hf.map z).ne_zero
  have hG : G ≠ 0 := gcd_ne_zero_of_right hg
  have hDiv : g ∣ F.map z := by
    have hR : R = (F.map z) %ₘ (f.map z) := map_modByMonic z hf
    rw [← modByMonic_add_div (F.map z) (f.map z), ← hR]
    exact dvd_add (gcd_dvd_right _ _) (dvd_mul_of_dvd_left (gcd_dvd_left _ _) _)
  have hF : (F.map z).Monic :=
    (monic_prod_of_monic (range m) (fun j : ℕ ↦ X - C (j : ℤ))
      (fun j _ ↦ monic_X_sub_C (j : ℤ))).map z
  have hSplit : (F.map z).Splits := by
    dsimp only [F]
    rw [Polynomial.map_prod]
    apply Splits.prod
    intro j _
    simpa only [Polynomial.map_sub, map_X, map_C] using Splits.X_sub_C (z (j : ℤ))
  have hSplitG : G.Splits := hSplit.of_dvd hF.ne_zero ((gcd_dvd_right H g).trans hDiv)
  have hSep : G.Separable := (cellSquarefreePolynomial_separable hm hp).of_dvd (gcd_dvd_left H g)
  have hRoots : G.roots.toFinset = g.roots.toFinset := by
    ext x
    simp only [Multiset.mem_toFinset, mem_roots hG, mem_roots hg, ← dvd_iff_isRoot]
    change (X - C x) ∣ gcd H g ↔ (X - C x) ∣ g
    rw [_root_.dvd_gcd_iff]
    exact ⟨And.right, fun hd ↦ ⟨dvd_iff_isRoot.mpr (cellSquarefreePolynomial_isRoot hp x), hd⟩⟩
  rw [factorialGcdRootCount, dite_eq_left (mem_filter.mp hp).2]
  change G.natDegree = g.roots.toFinset.card
  rw [← hRoots, Multiset.toFinset_card_of_nodup (Polynomial.nodup_roots hSep),
    hSplitG.natDegree_eq_card_roots]

/-- The common integral quotient whose reductions impose the monic polynomial,
the falling-factorial remainder, and the squarefree root test. -/
abbrev factorialCellRing (f : ℤ[X]) (m : ℕ) :=
  ℤ[X] ⧸ Ideal.span ({cellSquarefreePolynomial m, f, fallingRemainder f m} : Set ℤ[X])

/-- The quotient by all rational primes in a cell, taken in one ring. -/
def factorialCellIndex (f : ℤ[X]) (m : ℕ) : ℕ :=
  Nat.card (factorialCellRing f m ⧸ Ideal.span
    ({(primeCellProduct (fun _ ↦ 1) m : factorialCellRing f m)} : Set (factorialCellRing f m)))

theorem factorialCellIndex_eq_primeCellProduct {f : ℤ[X]} (hf : f.Monic) {m : ℕ} (hm : 4 ≤ m) :
    factorialCellIndex f m = primeCellProduct (factorialGcdRootCount f m) m := by
  classical
  let J := Ideal.span ({cellSquarefreePolynomial m, f, fallingRemainder f m} : Set ℤ[X])
  let I := (cellIndices m).filter Nat.Prime
  have hBase : primeCellProduct (fun _ ↦ 1) m = ∏ p ∈ I, p := by
    simp only [primeCellProduct, I, pow_one]
  unfold factorialCellIndex
  change Nat.card ((ℤ[X] ⧸ J) ⧸ Ideal.span ({(primeCellProduct (fun _ ↦ 1) m : ℤ[X] ⧸ J)} :
      Set (ℤ[X] ⧸ J))) = ∏ p ∈ I, p ^ factorialGcdRootCount f m p
  rw [hBase, card_quotient_prime_product _ I (fun _ hp ↦ (mem_filter.mp hp).2)]
  apply prod_congr rfl
  intro p hp
  have hPrime := (mem_filter.mp hp).2
  let : Fact p.Prime := ⟨hPrime⟩
  let z := Int.castRingHom (ZMod p)
  rw [Nat.card_congr (polynomialQuotientReduction J p).toEquiv]
  have hMap : J.map (Polynomial.mapRingHom z) =
      Ideal.span ({(cellSquarefreePolynomial m).map z, f.map z, (fallingRemainder f m).map z} :
        Set (ZMod p)[X]) := by
    simp only [J, Ideal.map_span, Set.image_insert_eq, Set.image_singleton]
    rfl
  change Nat.card ((ZMod p)[X] ⧸ J.map (Polynomial.mapRingHom z)) =
    p ^ factorialGcdRootCount f m p
  rw [hMap, card_poly_quotient_span_three (hf.map z).ne_zero, Nat.card_zmod,
    natDegree_squarefree_cell_gcd hf hm hp]

/-- The log difference between the rational prime product and the common
quotient cardinality. -/
def factorialIndexCellScore (f : ℤ[X]) (m : ℕ) : ℝ :=
  Real.log (primeCellProduct (fun _ ↦ 1) m : ℝ) - Real.log (factorialCellIndex f m : ℝ)

theorem cofinalDedekindPositiveArea_iff_indexCells
    (K : Type*) [Field K] [NumberField K] (θ : 𝓞 K) (hθ : 0 < RingOfIntegers.exponent θ) :
    DedekindCofinalPositiveArea K ↔ CofinalPositiveCellArea (factorialIndexCellScore (minpoly ℤ θ)) := by
  refine (cofinalDedekindPositiveArea_iff_factorialCells K θ hθ).trans
    (cofinalPositiveCellArea_congr (M := 4) fun m hm ↦ ?_)
  rw [factorialIndexCellScore, factorialCellIndex_eq_primeCellProduct (minpoly.monic θ.isIntegral) hm,
    productCellScore]

/-- Each field admits an integral polynomial giving its exact late-cell
comparison as a single quotient index. -/
theorem exists_factorialIndexCellCriterion (K : Type*) [Field K] [NumberField K] :
    ∃ f : ℤ[X], f.Monic ∧
      (DedekindCofinalPositiveArea K ↔ CofinalPositiveCellArea (factorialIndexCellScore f)) := by
  obtain ⟨θ, hθ⟩ := exists_integral_element_exponent_pos K
  exact ⟨minpoly ℤ θ, minpoly.monic θ.isIntegral, cofinalDedekindPositiveArea_iff_indexCells K θ hθ⟩

theorem dedekindZetaRH_of_factorialIndexCellArea
    (K : Type*) [Field K] [NumberField K] (θ : 𝓞 K) (hθ : 0 < RingOfIntegers.exponent θ)
    (hRH : RiemannHypothesis)
    (hArea : CofinalPositiveCellArea (factorialIndexCellScore (minpoly ℤ θ))) : DedekindZetaRH K :=
  dedekindZetaRH_of_cofinal_positive_area K hRH
    ((cofinalDedekindPositiveArea_iff_indexCells K θ hθ).mpr hArea)

#print axioms factorialCellIndex_eq_primeCellProduct
#print axioms cofinalDedekindPositiveArea_iff_indexCells
#print axioms exists_factorialIndexCellCriterion
#print axioms dedekindZetaRH_of_factorialIndexCellArea

end
end FieldTarget
