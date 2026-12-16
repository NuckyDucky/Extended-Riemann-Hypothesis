import CylinderRankMixed

/-! A second interpolation acts on the squared readings themselves.
The nodes are (log p)^(6t). Their independent variable is the index
of the diagonal in the original Newton list. -/
noncomputable section
namespace FieldTarget.RankPaint
open Finset Newton
open scoped Classical Polynomial

def diagonalFilter (a : ℝ) (t : ℕ) (F : Finset Nat.Primes) (w : Nat.Primes → ℝ) : ℝ[X] :=
  Lagrange.interpolate F (site (2*t)) (fun p => w p / (amplitude a t p)^2)

def factor (t : ℕ) (P : ℝ[X]) (k : ℕ) : ℝ :=
  P.coeff k * ((order t k).factorial:ℝ)^2

theorem diagonal_eval (a : ℝ) {t : ℕ} (ht : 0 < t) (P : ℝ[X]) (p : Nat.Primes) :
    (∑ k ∈ range (P.natDegree+1), factor t P k * energy (reading a (order t k) p)) =
      P.eval (site (2*t) p) * (amplitude a t p)^2 := by
  have he : site (2*t) p = site t p ^ 2 := by
    unfold site
    rw [← pow_mul,show 3*(2*t) = 3*t*2 by ring]
  rw [Polynomial.eval_eq_sum_range,sum_mul,he]
  refine sum_congr rfl fun k _ => ?_
  rw [factor,energy_eq,mul_assoc,← mul_pow,restore a ht,mul_pow,
    ← pow_mul,← pow_mul, Nat.mul_comm k 2]
  ring

theorem signed_recovery (a : ℝ) {t : ℕ} (ht : 0 < t) {F : Finset Nat.Primes}
    (w : Nat.Primes → ℝ) {p : Nat.Primes} (hp : p ∈ F) :
    let P := diagonalFilter a t F w
    (∑ k ∈ range (P.natDegree+1), factor t P k * energy (reading a (order t k) p)) = w p := by
  dsimp only
  rw [diagonal_eval a ht,diagonalFilter,Lagrange.eval_interpolate_at_node _
    (injective_site (show 0 < 2*t by omega)).injOn hp,
      div_mul_cancel₀ _ (sq_pos_of_pos (amplitude_pos a t p)).ne']

theorem degree_filter (a : ℝ) {t : ℕ} (ht : 0 < t) (F : Finset Nat.Primes)
    (w : Nat.Primes → ℝ) : (diagonalFilter a t F w).degree < F.card :=
  Lagrange.degree_interpolate_lt _ (injective_site (by omega : 0 < 2*t)).injOn

variable (L : Type) [Field L] [NumberField L]

def signedGram (B W : ℕ) (a : ℝ) (t : ℕ) (P : ℝ[X]) : ℝ :=
  ∑ k ∈ range (P.natDegree+1), factor t P k * discreteGram L B W a (order t k)

theorem signed_eq (B W : ℕ) (a : ℝ) {t : ℕ} (ht : 0 < t) (w : Nat.Primes → ℝ) :
    signedGram L B W a t (diagonalFilter a t (through W) w) =
      ∑ p ∈ through W, if B < p.val then (singles L p : ℝ) * w p else 0 := by
  simp only [signedGram,discreteGram,mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun p hp => ?_
  by_cases hb : B < p.val
  · simp only [ite_eq_left hb]
    have he := signed_recovery a ht w hp
    dsimp only at he
    refine Eq.trans ?_ (congrArg (fun x : ℝ => (singles L p:ℝ)*x) he)
    rw [mul_sum]
    exact sum_congr rfl fun k _ => by ring
  · simp [hb]

def signedSubset (S : Finset ℕ) (U V a : ℝ) (t : ℕ) :=
  diagonalFilter a t (primes V) (kernel S U V)

theorem signed_mixed {S : Finset ℕ} {U V : ℝ} (hs : S ⊆ cells U V)
    {B : ℕ} (hu : 2*(B:ℝ) ≤ U) (a : ℝ) {t : ℕ} (ht : 0 < t) :
    signedGram L B ⌈Real.exp V⌉₊ a t (signedSubset S U V a t) =
      combinedGram L V a t (subsetPolynomial S U V a t) := by
  rw [mixed_eq L S U V a ht,signedSubset,primes,signed_eq L _ _ a ht]
  refine sum_congr rfl fun p hp => ?_
  split
  · rfl
  · next h => simp [no_prefix hs hu (le_of_not_gt h)]

/-- All signs occur before any estimate. No change of window is used. -/
theorem cofinal_iff_signed [IsGalois ℚ L] (B : ℕ) (a : ℝ) {t : ℕ} (ht : 0 < t) :
    Cofinal L ↔
      ∀ κ : ℝ, 0 < κ → κ < 1/2 → ∃ δ > 0, ∀ U₀ : ℝ, ∃ U ≥ U₀, 0 ≤ U ∧
        ∀ S ⊆ cells U ((1+δ)*U), reference S U ((1+δ)*U) ≤ Real.exp (κ*U) +
          signedGram L B ⌈Real.exp ((1+δ)*U)⌉₊ a t (signedSubset S U ((1+δ)*U) a t) := by
  rw [cofinal_iff_mixed L a ht]
  unfold Mixed
  let f := fun κ U V : ℝ => ∀ S ⊆ cells U V, reference S U V ≤ Real.exp (κ*U) +
    combinedGram L V a t (subsetPolynomial S U V a t)
  let g := fun κ U V : ℝ => ∀ S ⊆ cells U V, reference S U V ≤ Real.exp (κ*U) +
    signedGram L B ⌈Real.exp V⌉₊ a t (signedSubset S U V a t)
  refine cofinal_replace f g (2*(B:ℝ)) fun κ U hu V => ?_
  exact forall_congr' fun S => forall_congr' fun hs => by rw [signed_mixed L hs hu a ht]

end FieldTarget.RankPaint
open FieldTarget.RankPaint
#print axioms signed_recovery
#print axioms signed_eq
#print axioms cofinal_iff_signed
