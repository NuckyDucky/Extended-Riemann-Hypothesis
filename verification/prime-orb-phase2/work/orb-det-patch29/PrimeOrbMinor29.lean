import PrimeOrbTriangleCore29
import Mathlib.LinearAlgebra.Matrix.Adjugate

/-!
# Extracting area from signed blocks

Matrix rows index the original columns, matrix columns index observations.
The readings at each observation can be shared among many columns.
-/
noncomputable section
namespace PrimeOrb.Triangle.Minor
open Finset FieldTarget FieldTarget.CylinderTest FieldTarget.AxisTables
open OAI.NumberTheory.Transcendence.Tensor.Diagonal.Crossing
open scoped Classical
set_option maxHeartbeats 1200000
variable {w r b : ℕ} {I : Type} [Fintype I] [DecidableEq I]

def Area (t : Fin r → Term w) (j : Fin r) : Prop :=
  ∃ f g, masks 33 t j f ∧ masks 33 t j g ∧
    pairing f (read (t j)) * pairing g target ≠
    pairing g (read (t j)) * pairing f target

theorem separates (hw : 0 < w) (t : Fin r → Term w) (ht : ∀ i, Binary (t i))
    (j : Fin r) (h : Area t j) : Separates 73 t := by
  obtain ⟨_,_,hf,hg,ne⟩ := h
  by_contra bad
  exact ne (rigid hw t ht bad j hf hg)

theorem of_pivot (hw : 3 ≤ w) (t : Fin (w+2) → Term w) (ht : ∀ i, Binary (t i))
    (j : Fin (w+2)) (f : Quad w → ℤ) (hf : masks 33 t j f)
    (hz : pairing f target = 0) (hn : pairing f (read (t j)) ≠ 0) : Area t j := by
  obtain ⟨g,hg,kill,ng⟩ := one_more hw (fun i => t (j.succAbove i)) (fun _ => ht _)
  have gm : masks 33 t j g := by
    refine ⟨hg,?_⟩
    intro i ne
    obtain ⟨a,rfl⟩ := Fin.exists_succAbove_eq ne
    exact kill a
  refine ⟨f,g,hf,gm,?_⟩
  rw [hz,mul_zero]
  exact mul_ne_zero hn ng

theorem det_bound (A : Matrix I I ℤ) :
    |A.det| ≤ ∏ k, ∑ i, |A i k| := by
  rw [Matrix.det_apply',Fintype.prod_sum]
  apply (abs_sum_le_sum_abs ..).trans
  let e : Equiv.Perm I → (I → I) := fun σ => σ
  have inj : Function.Injective e := fun _ _ h => Equiv.ext (congrFun h)
  calc
    _ = ∑ f ∈ univ.image e, ∏ k, |A (f k) k| := by
      rw [sum_image inj.injOn]
      apply sum_congr rfl
      intro σ _
      simp only [abs_mul,Int.cast_id,Equiv.Perm.sign_abs,one_mul,abs_prod,e]
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg (subset_univ _)
      (fun _ _ _ => prod_nonneg (fun _ _ => abs_nonneg _))

/-- Only the other observation costs are paid for each cofactor. -/
theorem cramer_bound (A : Matrix I I ℤ) (i k : I)
    (room : (∏ l ∈ univ.erase k, ∑ a, |A a l|) ≤ 2^(b*w)) :
    |A.cramer (Pi.single i 1) k| ≤ 2^(b*w) := by
  rw [Matrix.cramer_apply]
  apply (det_bound _).trans
  rw [← mul_prod_erase _ _ (mem_univ k)]
  have unit : (∑ a, |(A.updateCol k (Pi.single i 1)) a k|) = 1 := by
    rw [sum_eq_single_of_mem i (mem_univ _)]
    · simp
    · intro a _ ne
      simp [ne]
  rw [unit,one_mul]
  refine le_trans (le_of_eq (prod_congr rfl ?_)) room
  intro l hl
  simp only [Matrix.updateCol_ne (ne_of_mem_erase hl)]

def Room (w b : ℕ) (A : Matrix I I ℤ) : Prop :=
  ∀ k, (∏ l ∈ univ.erase k, ∑ a, |A a l|) ≤ 2^(b*w)

theorem room_of_bound (A : Matrix I I ℤ) (d : ℕ)
    (h : ∀ k, (∑ a, |A a k|) ≤ 2^d)
    (budget : d*(Fintype.card I - 1) ≤ b*w) : Room w b A := by
  intro k
  apply le_trans (prod_le_prod₀ (fun l _ => sum_nonneg (fun _ _ => abs_nonneg _))
    (fun l _ => h l))
  rw [prod_const,card_erase_of_mem (mem_univ _),card_univ,← pow_mul]
  exact pow_le_pow_right₀ (by decide) budget

/-- A point embedding of a cofactor vector retains its exact height. -/
theorem lift (A : Matrix I I ℤ) (i : I) (z : I → Quad w) (hz : Function.Injective z)
    (room : Room w b A) :
    ∃ f : Quad w → ℤ, (∀ q, |f q| ≤ 2^(b*w)) ∧
      ∀ F, pairing f F = ∑ k, A.cramer (Pi.single i 1) k * F (z k) :=
  Rectangle.place (by positivity) z hz _ (fun k => cramer_bound A i k (room k))

theorem response (A : Matrix I I ℤ) (i a : I) (d : ℤ) :
    (∑ k, A.cramer (Pi.single i 1) k * (d*A a k)) =
    d * (A.det * ((Pi.single i 1 : I → ℤ) a)) := by
  have h := congrFun (Matrix.mulVec_cramer A (Pi.single i (1:ℤ))) a
  change (∑ k, A a k * A.cramer (Pi.single i 1) k) = A.det * ((Pi.single i 1 : I → ℤ) a) at h
  rw [← h,mul_sum]
  exact sum_congr rfl (fun _ _ => by ring)

/-- Closed off-diagonal block. Each active column admits a separate nonzero
integer normalization. No input is required to belong to a single column. -/
theorem area (hw : 3 ≤ w) (t : Fin (w+2) → Term w) (ht : ∀ i, Binary (t i))
    (c : I → Fin (w+2)) (z : I → Quad w) (hz : Function.Injective z)
    (off : ∀ k, target (z k) = 0)
    (closed : ∀ j, j ∉ Set.range c → ∀ k, read (t j) (z k) = 0)
    (A : Matrix I I ℤ) (d : I → ℤ)
    (eq : ∀ a k, read (t (c a)) (z k) = d a * A a k)
    (det : A.det ≠ 0) (room : Room w 33 A)
    (i : I) (di : d i ≠ 0) : Area t (c i) := by
  obtain ⟨f,hf,pair⟩ := lift A i z hz room
  have hit (a : I) : pairing f (read (t (c a))) =
      d a * (A.det * ((Pi.single i 1 : I → ℤ) a)) := by
    rw [pair]
    simp_rw [eq]
    exact response _ _ _ _
  refine of_pivot hw t ht (c i) f ⟨hf,?_⟩ ?_ ?_
  · intro j ne
    by_cases h : j ∈ Set.range c
    · obtain ⟨a,rfl⟩ := h
      have an : a ≠ i := fun e => ne (congrArg c e)
      simp [hit,an]
    · rw [pair]
      simp [closed j h]
  · rw [pair]
    simp [off]
  · rw [hit,Pi.single_eq_same,mul_one]
    exact mul_ne_zero di det

theorem card_le (hw : 3 ≤ w) : w+3 ≤ 2^w := by
  induction w,hw using Nat.le_induction with
  | base => decide
  | succ x _ ih => rw [pow_succ]; omega

theorem small_budget (hw : 3 ≤ w) (A : Matrix I I ℤ)
    (hc : Fintype.card I ≤ w+3)
    (ha : ∀ i k, |A i k| ≤ 2^(2*w))
    (hs : Fintype.card I ≤ 12) : Room w 33 A := by
  apply room_of_bound A (3*w)
  · intro k
    apply (sum_le_sum (s := univ) (fun i _ => ha i k)).trans
    rw [sum_const,card_univ,nsmul_eq_mul,show 3*w=w+2*w by omega,pow_add]
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    exact_mod_cast hc.trans (card_le hw)
  · have z := Nat.mul_le_mul_left (3*w) (show Fintype.card I - 1 ≤ 11 by omega)
    omega

/-- Any nonsingular closed block on at most twelve columns gives area,
regardless of the signs, sizes, or overlap of its nonzero entries. -/
theorem twelve (hw : 3 ≤ w) (t : Fin (w+2) → Term w) (ht : ∀ i, Binary (t i))
    (c : I → Fin (w+2)) (hc : Function.Injective c)
    (z : I → Quad w) (hz : Function.Injective z)
    (off : ∀ k, target (z k) = 0)
    (closed : ∀ j, j ∉ Set.range c → ∀ k, read (t j) (z k) = 0)
    (det : (Matrix.of fun a k => read (t (c a)) (z k)).det ≠ 0)
    (hs : Fintype.card I ≤ 12) (i : I) : Area t (c i) := by
  apply area hw t ht c z hz off closed (Matrix.of fun a k => read (t (c a)) (z k))
    (fun _ => 1) (by simp) det _ i one_ne_zero
  have h := Fintype.card_le_of_injective _ hc
  rw [Fintype.card_fin] at h
  exact small_budget hw _ (by omega)
    (fun a k => CylinderTest.read_bound _ (ht (c a)) (z k)) hs

end PrimeOrb.Triangle.Minor
end

#print axioms PrimeOrb.Triangle.Minor.area
#print axioms PrimeOrb.Triangle.Minor.separates
#print axioms PrimeOrb.Triangle.Minor.room_of_bound
#print axioms PrimeOrb.Triangle.Minor.twelve
