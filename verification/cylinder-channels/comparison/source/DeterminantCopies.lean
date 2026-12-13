import DeterminantHeight
import CylinderDetError

/-! # Rank witnesses with the same cost as prime powers

The prime p appears in one diagonal slot for each unit of its exponent.
Its copies give exactly the rank loss at p and no loss at other primes.
Among matrices meeting these rank requirements the diagonal attains
the least possible Hadamard height.
-/

namespace FieldTarget.PrimePairs.CylinderDet

open DeterminantBudget
open scoped Classical

noncomputable section

variable (S : Finset Nat.Primes) (a : Nat.Primes → ℕ)

abbrev Copies := Σ p : S, Fin (a p.val)

def copies : Matrix (Copies S a) (Copies S a) ℤ :=
  Matrix.diagonal fun i => (i.1.val.val : ℤ)

def loss {ι : Type*} [Fintype ι] (A : Matrix ι ι ℤ) (p : Nat.Primes) : ℕ :=
  Fintype.card ι - (A.map (Int.castRingHom (ZMod p.val))).rank

theorem copies_det : (copies S a).det = (table S a).det := by
  rw [copies, table, Matrix.det_diagonal, Matrix.det_diagonal, Fintype.prod_sigma]
  simp

theorem copies_height : height (copies S a) = bill S a := by
  have hrow (i : Copies S a) :
      Real.sqrt (∑ j, (copies S a i j : ℝ)^2) = i.1.val.val := by
    rw [Finset.sum_eq_single i]
    · simp [copies, Real.sqrt_sq (Nat.cast_nonneg _)]
    · intro j _ hji
      simp [copies, Matrix.diagonal_apply_ne _ hji.symm]
    · simp
  simp only [height, hrow]
  simp only [Fintype.sum_sigma, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, bill_eq]
  exact (Finset.sum_subtype S (p := fun p => p ∈ S) (by simp)
    (fun p => (a p : ℝ) * Real.log p.val)).symm

theorem copies_rank (p : Nat.Primes) (hp : p ∈ S) :
    loss (copies S a) p = a p := by
  let : Fact (Nat.Prime p.val) := ⟨p.property⟩
  let d : Copies S a → ZMod p.val := fun i => (i.1.val.val : ZMod p.val)
  have he (i : Copies S a) : d i = 0 ↔ i.1 = (⟨p,hp⟩ : S) := by
    rw [show d i = (i.1.val.val : ZMod p.val) from rfl, ZMod.natCast_eq_zero_iff,
      Nat.prime_dvd_prime_iff_eq p.property i.1.val.property]
    exact ⟨fun h => Subtype.ext (Subtype.ext h.symm), fun h => by rw [h]⟩
  have hmap : (copies S a).map (Int.castRingHom (ZMod p.val)) = Matrix.diagonal d := by
    rw [copies, Matrix.diagonal_map (map_zero _)]
    congr 1
    ext i
    simp [d]
  have hc : Fintype.card {i : Copies S a // d i = 0} = a p :=
    (Fintype.card_congr ((Equiv.subtypeEquivProp (funext fun i => propext (he i))).trans
      (Equiv.sigmaSubtype (β := fun q : S => Fin (a q.val)) ⟨p,hp⟩))).trans (Fintype.card_fin _)
  have hle := Fintype.card_le_of_injective (fun i : {i : Copies S a // d i = 0} => i.val)
    Subtype.val_injective
  rw [loss, hmap, Matrix.rank_diagonal, Fintype.card_subtype_compl (fun i => d i = 0)]
  omega

variable {ι : Type*} [Fintype ι] [DecidableEq ι] (A : Matrix ι ι ℤ)

/-- Every admissible matrix has to pay for each prime at least this many times. -/
theorem table_dvd_det (hA : A.det ≠ 0) (he : ∀ p ∈ S, a p ≤ loss A p) :
    (table S a).det ∣ A.det := by
  rw [det_product]
  refine Finset.prod_dvd_of_coprime (fun p _ q _ hn => ?_) (fun p hp => ?_)
  · apply IsCoprime.pow
    rw [Int.isCoprime_iff_nat_coprime, Int.natAbs_natCast, Int.natAbs_natCast]
    exact (Nat.coprime_primes p.property q.property).mpr (fun h => hn (Subtype.ext h))
  · exact (pow_dvd_pow _ (he p hp)).trans (rank_pow_dvd A hA p.val p.property)

theorem bill_le_height (hA : A.det ≠ 0) (he : ∀ p ∈ S, a p ≤ loss A p) :
    bill S a ≤ height A := by
  refine le_trans (Real.log_le_log (Int.cast_pos.mpr (det_pos S a)) ?_) (det_height A hA)
  obtain ⟨k,hk⟩ := table_dvd_det S a A hA he
  have hk0 : k ≠ 0 := fun h => hA (by rw [hk, h, mul_zero])
  rw [hk, Int.cast_mul, abs_mul]
  refine (le_abs_self _).trans (le_mul_of_one_le_right (abs_nonneg _) ?_)
  exact_mod_cast Int.one_le_abs hk0

/-- A matrix may depend on the band and on the integer precision n.
It is common to all primes in that band. -/
def RankPass (x : Nat.Primes → ℝ) (u : ℝ) : Prop :=
  ∃ (n : ℕ) (ι : Type) (_ : Fintype ι) (_ : DecidableEq ι) (A : Matrix ι ι ℤ),
    0 < n ∧ A.det ≠ 0 ∧ (∀ p ∈ S, high x n p ≤ loss A p) ∧ height A < n * u

theorem rankPass_iff (x : Nat.Primes → ℝ) (hx : ∀ p ∈ S, 0 ≤ x p) {u : ℝ} :
    RankPass S x u ↔ total S x < u := by
  rw [pass_iff S x hx]
  constructor
  · rintro ⟨n,ι,_,_,A,hn,hA,he,hb⟩
    exact ⟨n,hn,(bill_le_height S _ A hA he).trans_lt hb⟩
  · rintro ⟨n,hn,hb⟩
    refine ⟨n,Copies S (high x n),inferInstance,inferInstance,copies S (high x n),hn,?_,?_,?_⟩
    · rw [copies_det]
      exact (det_pos _ _).ne'
    · intro p hp
      rw [copies_rank S _ p hp]
    · rwa [copies_height]

end
end FieldTarget.PrimePairs.CylinderDet

#print axioms FieldTarget.PrimePairs.CylinderDet.copies_det
#print axioms FieldTarget.PrimePairs.CylinderDet.copies_height
#print axioms FieldTarget.PrimePairs.CylinderDet.copies_rank
#print axioms FieldTarget.PrimePairs.CylinderDet.table_dvd_det
#print axioms FieldTarget.PrimePairs.CylinderDet.bill_le_height
#print axioms FieldTarget.PrimePairs.CylinderDet.rankPass_iff
