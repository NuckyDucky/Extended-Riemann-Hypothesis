import CatalogueMap
import GenericPower
import Energy
import RecursiveBudget
import Cylinder
import Characters
import Alphabet
import JointPrice
import Nesting

/-! Prime Orb, continuous edition, §39. Arithmetic functions use the
zero extension at 0. Products and inverses below are Dirichlet operations. -/
noncomputable section
namespace GrandRH.PrimeSupport
open Finset ArithmeticFunction

theorem logSeq_leibniz (a b : AF) :
    logSeq (a*b) = logSeq a*b + a*logSeq b := by
  ext n
  change Complex.log n * (a*b) n = (logSeq a*b) n + (a*logSeq b) n
  rw [ArithmeticFunction.mul_apply, ArithmeticFunction.mul_apply, ArithmeticFunction.mul_apply,
      Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun x hx => ?_
  obtain ⟨hm,hn⟩ := Nat.ne_zero_of_mem_divisorsAntidiagonal hx
  have hlog : Complex.log n = Complex.log x.1 + Complex.log x.2 := by
    rw [← (Nat.mem_divisorsAntidiagonal.mp hx).1, ← Complex.ofReal_natCast,
      ← Complex.ofReal_natCast x.1, ← Complex.ofReal_natCast x.2, Nat.cast_mul,
      ← Complex.ofReal_log (by positivity), ← Complex.ofReal_log (by positivity),
      ← Complex.ofReal_log (by positivity), Real.log_mul (by positivity) (by positivity),
      Complex.ofReal_add]
  rw [hlog]
  simp only [logSeq, LSeries.logMul, ArithmeticFunction.coe_mk]
  ring

theorem channel_product {a b : AF} (ha : a 1 = 1) (hb : b 1 = 1) :
    channel (a*b) = channel a + channel b := by
  apply Eq.symm
  apply unique (by rw [mul_apply_one, ha, hb, one_mul])
  rw [logSeq_leibniz, ← equation ha, ← equation hb]
  ring

theorem inverse_normalized {a : AF} (ha : a 1 = 1) : Ring.inverse a 1 = 1 := by
  have h := congrArg (fun f : AF => f 1) (Ring.mul_inverse_cancel a (unit ha))
  simpa [mul_apply_one,ha] using h

theorem channel_inverse {a : AF} (ha : a 1 = 1) :
    channel (Ring.inverse a) = - channel a := by
  have h := channel_product ha (inverse_normalized ha)
  rw [Ring.mul_inverse_cancel a (unit ha)] at h
  have hz : channel (1 : AF) = 0 := by
    have h1 : (1 : AF) 1 = 1 := by simp
    have e := channel_product h1 h1
    rw [one_mul] at e
    exact add_left_cancel ((add_zero _).trans e).symm
  rw [hz] at h
  exact eq_neg_of_add_eq_zero_left (by rw [add_comm]; exact h.symm)

theorem prefix_real (a b : Multiplicative) {X : ℝ} (hX : 1 ≤ X) :
    (∀ i : ℕ, (i : ℝ) ≤ X → a.val i = b.val i) ↔
    (∀ p : Nat.Primes, ∀ r : ℕ, ((p.val^(r+1) : ℕ) : ℝ) ≤ X →
      coordinates a (p,r) = coordinates b (p,r)) := by
  simpa only [Nat.le_floor_iff (show 0 ≤ X by linarith)] using prefix_iff a b ⌊X⌋₊

/-- Arbitrary finite data have a normalized multiplicative extension,
and every extension gives the same prefix. No tail values are supplied. -/
theorem finite_extension (N : ℕ)
    (x : ∀ p : Nat.Primes, ∀ r : ℕ, p.val^(r+1) ≤ N → ℂ) :
    ∃ a : Multiplicative,
      (∀ (p : Nat.Primes) (r : ℕ) (h : p.val^(r+1) ≤ N), coordinates a (p,r) = x p r h) ∧
      ∀ b : Multiplicative,
        (∀ (p : Nat.Primes) (r : ℕ) (h : p.val^(r+1) ≤ N), coordinates b (p,r) = x p r h) →
        ∀ i ≤ N, a.val i = b.val i := by
  let y : Cylinder := fun pr =>
    if h : pr.1.val^(pr.2+1) ≤ N then x pr.1 pr.2 h else 0
  have hy : ∀ (p : Nat.Primes) (r : ℕ) (h : p.val^(r+1) ≤ N),
      coordinates (coordinates.symm y) (p,r) = x p r h := by
    intro p r h
    rw [Equiv.apply_symm_apply]
    exact dite_eq_left h
  refine ⟨coordinates.symm y, hy, fun b hb => (prefix_iff _ _ N).mpr ?_⟩
  intro p r h
  exact (hy p r h).trans (hb p r h).symm

theorem degree_two_step (α β : ℂ) (r : ℕ) :
    α^(r+2) + β^(r+2) = (α+β)*(α^(r+1)+β^(r+1)) - α*β*(α^r+β^r) := by
  simp only [pow_succ]
  ring

#print axioms finite_extension
#print axioms degree_two_step
#print axioms GrandRH.EulerFactor.power_read
#print axioms GrandRH.Standard.all_ranks
#print axioms support_iff
#print axioms exact_roundtrip
#print axioms prefix_iff
#print axioms local_rule
#print axioms logSeq_leibniz
#print axioms channel_product
#print axioms channel_inverse
#print axioms prefix_real
end GrandRH.PrimeSupport


namespace DeltaEnergy
open Finset

/-- Both coordinates of the finite prefix, including its endpoint. -/
def partialC (S : Finset ℕ) (a : ℕ → ℂ) (j : ℕ) :=
  ∑ n ∈ S, if n ≤ j then a n else 0

theorem partialC_sq (S : Finset ℕ) (a : ℕ → ℂ) (j : ℕ) :
    ‖partialC S a j‖^2 =
      before S (fun n => (a n).re) j ^ 2 + before S (fun n => (a n).im) j ^ 2 := by
  have he : partialC S a j =
      ⟨before S (fun n => (a n).re) j, before S (fun n => (a n).im) j⟩ := by
    induction S using Finset.induction_on with
    | empty => simp [partialC,before]; rfl
    | @insert i s hi ih =>
      unfold partialC before at *
      rw [sum_insert hi, sum_insert hi, sum_insert hi, ih]
      split <;> rfl
  rw [he, Complex.sq_norm, Complex.normSq_apply]
  simp [sq]

theorem complex_terminal (S : Finset ℕ) (a : ℕ → ℂ) (f : ℕ → ℝ)
    (J : ℕ) (h : ∀ n ∈ S, n ≤ J) :
    (∑ j ∈ range J, (f j-f (j+1))*‖partialC S a j‖^2) + f J*‖partialC S a J‖^2 =
      ∑ n ∈ S, ∑ m ∈ S, f (max n m)*(a n * star (a m)).re := by
  simp only [partialC_sq, Complex.mul_re, Complex.star_def, Complex.conj_re, Complex.conj_im,
    mul_neg, sub_neg_eq_add, mul_add, sum_add_distrib]
  rw [← energy S (fun n => (a n).re) f J h, ← energy S (fun n => (a n).im) f J h]
  ring

#print axioms complex_terminal
end DeltaEnergy

namespace GrandRH.RecursiveBudget
open Finset
open scoped ENNReal

abbrev Plan (b : ℕ → ℕ) :=
  {w : ∀ i : ℕ, Fin (b i) → ℝ // ∀ i, weight (w i) = 1}

/-- Infimum of the full product-price series, even for divergent bills. -/
theorem optimal_tariffs (b : ℕ → ℕ) (hb : ∀ i, 0 < b i) (ω : ℕ → ℝ≥0∞) :
    (⨅ w : Plan b, ∑' j : ℕ, ω j * ENNReal.ofReal (3 * ∏ i ∈ range j, size (w.val i))) =
    ∑' j : ℕ, ω j * ENNReal.ofReal (3 / ∏ i ∈ range j, (b i : ℝ)) := by
  let u : ∀ i : ℕ, Fin (b i) → ℝ := fun i _ => (b i : ℝ)⁻¹
  have hu : ∀ i, weight (u i) = 1 := by
    intro i
    have hn : (b i : ℝ) ≠ 0 := by exact_mod_cast (hb i).ne'
    simp [weight,u,hn]
  have hs : ∀ i, size (u i) = (b i : ℝ)⁻¹ := by
    intro i
    have hn : (b i : ℝ) ≠ 0 := by exact_mod_cast (hb i).ne'
    simp [size,u]
    field_simp
  apply le_antisymm
  · refine iInf_le_of_le (⟨u,hu⟩ : Plan b) ?_
    simp only [hs, prod_inv_distrib, div_eq_mul_inv, le_refl]
  · refine le_iInf fun w => ?_
    apply CompleteLattice.summable.tsum_le_tsum _ CompleteLattice.summable
    intro j
    apply mul_le_mul_right
    apply ENNReal.ofReal_le_ofReal
    rw [div_eq_mul_inv, ← prod_inv_distrib]
    refine mul_le_mul_of_nonneg_left (prod_le_prod₀ (fun i _ => by positivity) ?_) (by norm_num)
    intro i _
    have hc := capacity (w.val i) (w.property i)
    rw [Fintype.card_fin, mul_comm] at hc
    apply (inv_le_iff_one_le_mul₀ (show 0 < (b i : ℝ) by exact_mod_cast hb i)).mpr
    simpa only [mul_comm] using hc

/-- Addresses are digit tuples. Splitting off the last digit is
exactly the disjoint block step of the coefficient recursion. -/
def blockPrice {b : ℕ → ℕ} (w : Plan b) (j : ℕ) :=
  3 * ∑ d : (i : Fin j) → Fin (b i.val), (∏ i, w.val i.val (d i))^2

theorem block_price_eq {b : ℕ → ℕ} (w : Plan b) (j : ℕ) :
    blockPrice w j = 3 * ∏ i ∈ range j, size (w.val i) := by
  unfold blockPrice
  congr 1
  rw [← Fin.prod_univ_eq_prod_range]
  simp only [size, ← Finset.prod_pow]
  exact (Fintype.prod_sum (fun (i : Fin j) (x : Fin (b i.val)) => (w.val i.val x)^2)).symm

theorem full_level_bill (b : ℕ → ℕ) (hb : ∀ i, 0 < b i) (ω : ℕ → ℝ≥0∞) :
    (⨅ w : Plan b, ∑' j : ℕ, ω j * ENNReal.ofReal (blockPrice w j)) =
    ∑' j : ℕ, ω j * ENNReal.ofReal (3 / ∏ i ∈ range j, (b i : ℝ)) := by
  simp only [block_price_eq]
  exact optimal_tariffs b hb ω

/-- The retained score for alpha + (1-alpha) U. The distinguished
index z represents the zero word in the coefficient array. -/
theorem retained_score {ι : Type*} [Fintype ι] [DecidableEq ι]
    (u : ι → ℝ) (z : ι) (θ : ℝ) (h : 0 ≤ θ) (h' : θ ≤ 1) :
    let α : ℂ := ⟨θ, Real.sqrt (θ*(1-θ))⟩
    3 * ∑ i, ‖(if i = z then α else 0) + (1-α)*(u i : ℂ)‖^2 =
      3 * (θ + (1-θ)*size u) := by
  intro α
  have hs := Real.sq_sqrt (show 0 ≤ θ*(1-θ) from mul_nonneg h (sub_nonneg.mpr h'))
  have hp (i : ι) :
      ‖(if i = z then α else 0) + (1-α)*(u i : ℂ)‖^2 =
      (if i = z then θ else 0) + (1-θ)*(u i)^2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    split <;> simp [α]
    · linear_combination (1-u i)^2 * hs
    · linear_combination (u i)^2 * hs
  simp_rw [hp]
  simp [sum_add_distrib, size, mul_sum]

#print axioms GrandRH.PrimeSupport.inverse_normalized
#print axioms DeltaEnergy.partialC_sq
#print axioms retained_score
#print axioms block_price_eq
#print axioms full_level_bill
#print axioms optimal_tariffs
end GrandRH.RecursiveBudget

#print axioms GrandRH.Disk.log_test
#print axioms GrandRH.Disk.riemann_iff
#print axioms GrandRH.Disk.dirichlet_iff
#print axioms GrandRH.Nesting.stopped
#print axioms DeltaTower.kernel
#print axioms DeltaTower.allDegrees
#print axioms GrandRH.Cylinder.tower_criterion
#print axioms GrandRH.Alphabet.sharp
#print axioms GrandRH.Alphabet.count_paths
#print axioms GrandRH.Alphabet.two_slots
#print axioms GrandRH.JointPrice.finite_dual



