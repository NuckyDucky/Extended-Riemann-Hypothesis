import Mathlib.Data.Nat.Choose.Basic
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.RingTheory.MvPowerSeries.Basic
import Mathlib.Data.Finsupp.Weight

/-! Removing the two pure factors from a theta germ acts on Taylor
derivatives by unitriangular matrices on finite lower sets of indices. The
weighted comparison also requires preservation of the specified lattices. -/

namespace SuperZetaResearch.LiuComparison

open Finset Matrix

section Derivatives

variable {R ι κ : Type*} [CommRing R]

private def indexFactorial [Fintype ι] (a : ι →₀ ℕ) : ℕ :=
  ∏ k, (a k).factorial

private def indexChoose [Fintype ι] (a b : ι →₀ ℕ) : ℕ :=
  ∏ k, (a k).choose (b k)

private theorem indexChoose_mul_factorial [Fintype ι] {a b : ι →₀ ℕ} (h : b ≤ a) :
    indexChoose a b * indexFactorial b * indexFactorial (a - b) = indexFactorial a := by
  simp only [indexChoose, indexFactorial, ← prod_mul_distrib]
  apply prod_congr rfl
  intro i _
  exact Nat.choose_mul_factorial_mul_factorial (h i)

/-- The actual derivative at the origin, with the multi-index factorial. -/
noncomputable def thetaDerivative [Fintype ι] (a : ι →₀ ℕ) :
    MvPowerSeries ι R →ₗ[R] R :=
  (indexFactorial a : R) • MvPowerSeries.coeff a

private theorem thetaDerivative_apply [Fintype ι] (a : ι →₀ ℕ) (f : MvPowerSeries ι R) :
    thetaDerivative a f = (indexFactorial a : R) * MvPowerSeries.coeff a f := rfl

/-- The Leibniz matrix for multiplication by one pure factor. -/
noncomputable def thetaJetMultiplier [Fintype ι] (S : Finset (ι →₀ ℕ))
    (f : MvPowerSeries ι R) : Matrix S S R := by
  classical
  exact fun a b ↦ if b.val ≤ a.val then
    (indexChoose a.val b.val : R) * thetaDerivative (a.val - b.val) f else 0

/-- Passing from Taylor coefficients to derivatives conjugates the
multiplier by the multi-index factorials. This identity uses no division. -/
theorem theta_jet_multiplier_factorial [Fintype ι] (S : Finset (ι →₀ ℕ))
    (f : MvPowerSeries ι R) (a b : S) :
    thetaJetMultiplier S f a b * (indexFactorial b.val : R) =
      (indexFactorial a.val : R) * (if b.val ≤ a.val then
        MvPowerSeries.coeff (a.val - b.val) f else 0) := by
  classical
  simp only [thetaJetMultiplier]
  split_ifs with h
  · have hfac :
        (indexChoose a.val b.val : R) * (indexFactorial b.val : R) *
          (indexFactorial (a.val - b.val) : R) = (indexFactorial a.val : R) := by
      simpa only [Nat.cast_mul] using
        congrArg (fun n : ℕ ↦ (n : R)) (indexChoose_mul_factorial h)
    rw [thetaDerivative_apply, ← hfac]
    ring
  · simp

/-- The divisibility test cancels the common factorial when the target
lattice expresses its derivative coordinates in factorial units. -/
theorem theta_jet_factorial_divisibility [IsDomain R] [CharZero R]
    [Fintype ι] (S : Finset (ι →₀ ℕ)) (f : MvPowerSeries ι R) (s : S → R) (a b : S) :
    ((indexFactorial a.val : R) * s a ∣
      thetaJetMultiplier S f a b * ((indexFactorial b.val : R) * s b)) ↔
      s a ∣ (if b.val ≤ a.val then MvPowerSeries.coeff (a.val - b.val) f else 0) * s b := by
  classical
  have hn : (indexFactorial a.val : R) ≠ 0 :=
    Nat.cast_ne_zero.mpr (prod_ne_zero_iff.mpr fun i _ ↦ Nat.factorial_ne_zero (a.val i))
  rw [← mul_assoc, theta_jet_multiplier_factorial, mul_assoc, mul_dvd_mul_iff_left hn]

private theorem thetaDerivative_mul [Fintype ι] (S : Finset (ι →₀ ℕ))
    (hS : IsLowerSet (S : Set (ι →₀ ℕ))) (f g : MvPowerSeries ι R) (a : S) :
    thetaDerivative a.val (f * g) =
      ∑ b : S, thetaJetMultiplier S f a b * thetaDerivative b.val g := by
  classical
  have hle {u : (ι →₀ ℕ) × (ι →₀ ℕ)} (hu : u ∈ antidiagonal a.val) :
      u.2 ≤ a.val := by
    rw [← mem_antidiagonal.mp hu]
    exact le_add_self
  rw [thetaDerivative_apply, MvPowerSeries.coeff_mul, mul_sum]
  simp only [thetaJetMultiplier, ite_mul, zero_mul]
  rw [← sum_filter]
  refine sum_bij (fun u hu ↦ (⟨u.2, hS (hle hu) a.property⟩ : S)) ?_ ?_ ?_ ?_
  · intro u hu
    exact mem_filter.mpr ⟨mem_univ _, hle hu⟩
  · intro u hu v hv huv
    have he : u.2 = v.2 := congrArg Subtype.val huv
    apply Prod.ext _ he
    have h := mem_antidiagonal.mp hu
    rw [he] at h
    exact add_right_cancel (h.trans (mem_antidiagonal.mp hv).symm)
  · intro b hb
    have hba := (mem_filter.mp hb).2
    refine ⟨(a.val - b.val, b.val), ?_, rfl⟩
    exact mem_antidiagonal.mpr (tsub_add_cancel_of_le hba)
  · intro u hu
    have he : a.val - u.2 = u.1 := by rw [← mem_antidiagonal.mp hu, add_tsub_cancel_right]
    have hfac :
        (indexChoose a.val u.2 : R) * (indexFactorial u.2 : R) *
          (indexFactorial (a.val - u.2) : R) = (indexFactorial a.val : R) := by
      simpa only [Nat.cast_mul] using
        congrArg (fun n : ℕ ↦ (n : R)) (indexChoose_mul_factorial (hle hu))
    simp only [thetaDerivative_apply]
    rw [← hfac, he]
    ring

/-- The two lists of weighted derivatives of the same double series. -/
noncomputable def thetaJetMatrix [Fintype ι] [Fintype κ] (S : Finset (ι →₀ ℕ))
    (T : Finset (κ →₀ ℕ)) (F : MvPowerSeries κ (MvPowerSeries ι R)) : Matrix S T R :=
  fun a b ↦ thetaDerivative a.val (thetaDerivative b.val F)

private theorem thetaDerivative_C_mul [Fintype ι] (a : ι →₀ ℕ)
    (r : R) (g : MvPowerSeries ι R) :
    thetaDerivative a (MvPowerSeries.C r * g) = r * thetaDerivative a g := by
  simp only [thetaDerivative_apply, MvPowerSeries.coeff_C_mul, mul_left_comm]

private theorem thetaJetMatrix_mul_left [Fintype ι] [Fintype κ]
    (S : Finset (ι →₀ ℕ)) (T : Finset (κ →₀ ℕ)) (hS : IsLowerSet (S : Set (ι →₀ ℕ)))
    (f : MvPowerSeries ι R) (F : MvPowerSeries κ (MvPowerSeries ι R)) :
    thetaJetMatrix S T (MvPowerSeries.C f * F) =
      thetaJetMultiplier S f * thetaJetMatrix S T F := by
  ext a b
  change thetaDerivative a.val (thetaDerivative b.val (MvPowerSeries.C f * F)) = _
  have he : thetaDerivative b.val (MvPowerSeries.C f * F) = f * thetaDerivative b.val F := by
    simp only [thetaDerivative_apply, MvPowerSeries.coeff_C_mul, mul_left_comm]
  rw [he, thetaDerivative_mul S hS, Matrix.mul_apply]
  rfl

private theorem thetaJetMatrix_mul_right [Fintype ι] [Fintype κ]
    (S : Finset (ι →₀ ℕ)) (T : Finset (κ →₀ ℕ)) (hT : IsLowerSet (T : Set (κ →₀ ℕ)))
    (g : MvPowerSeries κ R) (F : MvPowerSeries κ (MvPowerSeries ι R)) :
    thetaJetMatrix S T (MvPowerSeries.map MvPowerSeries.C g * F) =
      thetaJetMatrix S T F * (thetaJetMultiplier T g)ᵀ := by
  classical
  ext a b
  change thetaDerivative a.val (thetaDerivative b.val (MvPowerSeries.map MvPowerSeries.C g * F)) = _
  rw [thetaDerivative_mul T hT, map_sum, Matrix.mul_apply]
  apply sum_congr rfl
  intro c _
  have he : thetaJetMultiplier T (MvPowerSeries.map (MvPowerSeries.C (σ := ι)) g) b c =
      MvPowerSeries.C (thetaJetMultiplier T g b c) := by
    simp only [thetaJetMultiplier]
    split_ifs with h
    · simp only [thetaDerivative_apply, MvPowerSeries.coeff_map, map_mul, map_natCast]
    · rw [map_zero]
  rw [he, thetaDerivative_C_mul, mul_comm]
  rfl

/-- The Taylor derivative matrix of the positive section is obtained
from the mixed quotient by one Leibniz matrix on each list of variables. -/
theorem theta_jet_pure_factors [Fintype ι] [Fintype κ]
    (S : Finset (ι →₀ ℕ)) (T : Finset (κ →₀ ℕ))
    (hS : IsLowerSet (S : Set (ι →₀ ℕ))) (hT : IsLowerSet (T : Set (κ →₀ ℕ)))
    (f : MvPowerSeries ι R) (g : MvPowerSeries κ R)
    (F : MvPowerSeries κ (MvPowerSeries ι R)) :
    thetaJetMatrix S T (MvPowerSeries.C f * (MvPowerSeries.map MvPowerSeries.C g * F)) =
      thetaJetMultiplier S f * thetaJetMatrix S T F * (thetaJetMultiplier T g)ᵀ := by
  rw [thetaJetMatrix_mul_left S T hS, thetaJetMatrix_mul_right S T hT, Matrix.mul_assoc]

private theorem index_eq_of_le_of_degree_eq {a b : ι →₀ ℕ} (hle : a ≤ b)
    (hdeg : a.degree = b.degree) : a = b := by
  have h := congrArg Finsupp.degree (add_tsub_cancel_of_le hle)
  simp only [map_add, hdeg, Nat.add_eq_left] at h
  exact hle.antisymm (tsub_eq_zero_iff_le.mp ((Finsupp.degree_eq_zero_iff _).mp h))

/-- Pure factors of constant term one have determinant one on these
jets, including when the ring has positive characteristic. -/
theorem theta_jet_multiplier_det [Fintype ι] [DecidableEq ι] (S : Finset (ι →₀ ℕ))
    (f : MvPowerSeries ι R) (hf : MvPowerSeries.constantCoeff f = 1) :
    (thetaJetMultiplier S f).det = 1 := by
  classical
  let degree : S → ℕᵒᵈ := fun i ↦ OrderDual.toDual i.val.degree
  have hTri : (thetaJetMultiplier S f).BlockTriangular degree := by
    intro a b hab
    have hlt : a.val.degree < b.val.degree := hab
    have hn : ¬ b.val ≤ a.val := fun hle ↦ hlt.not_ge (Finsupp.degree_mono hle)
    simp [thetaJetMultiplier, hn]
  rw [hTri.det]
  apply prod_eq_one
  intro d _
  have hBlock : (thetaJetMultiplier S f).toSquareBlock degree d = 1 := by
    ext a b
    have he : a.val.val.degree = b.val.val.degree :=
      congrArg OrderDual.ofDual (a.property.trans b.property.symm)
    change thetaJetMultiplier S f a.val b.val = (1 : Matrix _ _ R) a b
    by_cases hle : b.val.val ≤ a.val.val
    · have hEq : a = b := Subtype.ext (Subtype.ext (index_eq_of_le_of_degree_eq hle he.symm).symm)
      subst b
      simp [thetaJetMultiplier, indexChoose, thetaDerivative_apply, indexFactorial, hf]
    · have hne : a ≠ b := fun h ↦ hle (h ▸ le_rfl)
      simp [thetaJetMultiplier, hle, hne]
  rw [hBlock, Matrix.det_one]

/-- The complete derivative determinant reads the same for the mixed
quotient and for the section before removing its pure factors. -/
theorem theta_jet_det_remove_pure_factors [Fintype ι] [Fintype κ]
    [DecidableEq ι] [DecidableEq κ]
    (S : Finset (ι →₀ ℕ)) (T : Finset (κ →₀ ℕ)) (e : T ≃ S)
    (hS : IsLowerSet (S : Set (ι →₀ ℕ))) (hT : IsLowerSet (T : Set (κ →₀ ℕ)))
    {f : MvPowerSeries ι R} {g : MvPowerSeries κ R}
    (hf : MvPowerSeries.constantCoeff f = 1) (hg : MvPowerSeries.constantCoeff g = 1)
    (F : MvPowerSeries κ (MvPowerSeries ι R)) :
    ((thetaJetMatrix S T (MvPowerSeries.C f *
      (MvPowerSeries.map MvPowerSeries.C g * F))).submatrix id e.symm).det =
    ((thetaJetMatrix S T F).submatrix id e.symm).det := by
  classical
  rw [theta_jet_pure_factors S T hS hT]
  rw [show (thetaJetMultiplier S f * thetaJetMatrix S T F * (thetaJetMultiplier T g)ᵀ).submatrix
      id e.symm =
      thetaJetMultiplier S f * (thetaJetMatrix S T F).submatrix id e.symm *
        ((thetaJetMultiplier T g)ᵀ).submatrix e.symm e.symm by
    rw [Matrix.submatrix_mul _ _ id e.symm e.symm e.symm.bijective,
      Matrix.submatrix_mul _ _ id id e.symm Function.bijective_id, Matrix.submatrix_id_id]]
  rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_submatrix_equiv_self, Matrix.det_transpose,
    theta_jet_multiplier_det S f hf, theta_jet_multiplier_det T g hg, one_mul, mul_one]

end Derivatives

section WeightedLattice

variable {R ι : Type*} [CommRing R] [IsDomain R] [Fintype ι] [DecidableEq ι]

private theorem theta_weighted_lattice_factor (U : Matrix ι ι R)
    (s : ι → R) (hs : ∀ i, s i ≠ 0) :
    (∃ V : Matrix ι ι R, U * diagonal s = diagonal s * V ∧ V.det = U.det) ↔
      ∀ i j, s i ∣ U i j * s j := by
  constructor
  · rintro ⟨V, h, _⟩ i j
    have hij := congrArg (fun M : Matrix ι ι R ↦ M i j) h
    rw [Matrix.mul_diagonal, Matrix.diagonal_mul] at hij
    exact ⟨V i j, hij⟩
  · intro h
    choose v hv using h
    let V : Matrix ι ι R := v
    have he : U * diagonal s = diagonal s * V := by
      ext i j
      rw [Matrix.mul_diagonal, Matrix.diagonal_mul]
      exact hv i j
    have hd := congrArg Matrix.det he
    rw [Matrix.det_mul, Matrix.det_mul, mul_comm U.det] at hd
    have hn : (diagonal s).det ≠ 0 := by
      rw [Matrix.det_diagonal]
      exact prod_ne_zero_iff.mpr (fun i _ ↦ hs i)
    exact ⟨V, he, mul_left_cancel₀ hn hd.symm⟩

/-- A determinant-one change preserves the lattice with coordinate scales
`s` exactly when each scaled input coordinate has the required divisibility. -/
theorem theta_weighted_lattice_transport (U : Matrix ι ι R) (hU : U.det = 1)
    (s : ι → R) (hs : ∀ i, s i ≠ 0) :
    (∃ V : Matrix ι ι R, U * diagonal s = diagonal s * V ∧ V.det = 1) ↔
      ∀ i j, s i ∣ U i j * s j := by
  simpa only [hU] using theta_weighted_lattice_factor U s hs

/-- Row clearing makes the weighted transport integral and contributes
exactly the product of the clearing factors to the determinant. -/
theorem theta_weighted_lattice_clearing (U : Matrix ι ι R) (hU : U.det = 1)
    (s c : ι → R) (hs : ∀ i, s i ≠ 0) :
    (∃ V : Matrix ι ι R, (diagonal c * U) * diagonal s = diagonal s * V ∧
      V.det = ∏ i, c i) ↔
      ∀ i j, s i ∣ c i * U i j * s j := by
  simpa only [Matrix.det_mul, Matrix.det_diagonal, hU, mul_one, Matrix.diagonal_mul] using
    theta_weighted_lattice_factor (diagonal c * U) s hs

end WeightedLattice

section Pairing

variable {R m n k : Type*} [CommRing R] [Fintype m] [DecidableEq m]

/-- At paired coefficient embeddings, the transported pairing gives the
same Gram matrix for any selected columns. The two orders may use
different changes of coordinates. -/
theorem theta_paired_gram_transport [Fintype n] [DecidableEq n]
    (U L : Matrix m m R) (V K : Matrix n n R)
    (hU : L * U = 1) (hV : K * V = 1) (H : Matrix m n R)
    (X : Matrix m k R) (Y : Matrix n k R) :
    (U * X)ᵀ * (Lᵀ * H * K) * (V * Y) = Xᵀ * H * Y := by
  calc
    _ = Xᵀ * ((L * U)ᵀ * H * (K * V)) * Y := by
      simp only [Matrix.transpose_mul, Matrix.mul_assoc]
    _ = _ := by simp [hU, hV]

/-- Eliminating a common invertible lower-degree block cancels the
changes of the high rows and columns by those lower rows and columns. -/
theorem theta_schur_block_transport (A L : Matrix m m R)
    (hL : L * A = 1) (hR : A * L = 1)
    (B Y : Matrix m n R) (C X : Matrix n m R) (D : Matrix n n R) :
    (D + X * B + C * Y + X * A * Y) - (X * A + C) * L * (A * Y + B) =
      D - C * L * B := by
  have h : (X * A + C) * L * (A * Y + B) =
      X * B + C * Y + X * A * Y + C * L * B := by
    have hCY : (C * L) * (A * Y) = C * Y := by
      rw [← Matrix.mul_assoc, Matrix.mul_assoc C L A, hL, Matrix.mul_one]
    rw [Matrix.add_mul, Matrix.mul_assoc X A L, hR, Matrix.mul_one,
      Matrix.add_mul, Matrix.mul_add, Matrix.mul_add, hCY]
    simp only [Matrix.mul_assoc]
    abel
  rw [h]
  abel

end Pairing

#print axioms theta_jet_pure_factors
#print axioms theta_jet_multiplier_factorial
#print axioms theta_jet_factorial_divisibility
#print axioms theta_jet_multiplier_det
#print axioms theta_jet_det_remove_pure_factors
#print axioms theta_weighted_lattice_transport
#print axioms theta_weighted_lattice_clearing
#print axioms theta_paired_gram_transport
#print axioms theta_schur_block_transport

end SuperZetaResearch.LiuComparison
