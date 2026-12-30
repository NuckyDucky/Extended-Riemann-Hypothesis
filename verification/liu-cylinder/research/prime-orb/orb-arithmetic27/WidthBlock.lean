import WidthBoard
import WidthTriple

/-! ## The exact triple calculation at every signed block

Adapts the Prime Orb word and carry proofs and OpenAI math DigitSum
(revision 0a7d702ba75db81ba09de7600adeefcd637588c1, Apache-2.0).
-/
noncomputable section
namespace OrbArithmetic.Spectrum
open OrbArithmetic.Thin OrbArithmetic.Radix
open scoped Classical
open FieldTarget Filter NumberField Real
open OAI.NumberTheory.ExtendedRiemannHypothesis
open Primes DigitSum Resonance Birth
open OAI.NumberTheory.Transcendence.Tensor (Plane)
set_option maxHeartbeats 900000
set_option maxRecDepth 5000
set_option linter.concreteInstances false
open FieldTarget.WordTrial (rate rate_lower)
open FieldTarget.AxisLedger (carryOverhead Extended liftPart)

open OrbDelay OrbDelay.SignCount
open OrbArithmetic.Signed OrbArithmetic.Cylinders
variable {K : Type} [Field K] {v : AbsoluteValue K ℝ} (J : PlanePrice v) (a : Finset Plane)

def budgetBits (d : ℕ) : ℝ := 3^(d+1) - (3^d+1)/4

lemma aggregate (d : ℕ) :
    ∑ i : Ix d, (3 - if SignCount.node true i then 1/2 else 1/4 : ℝ) = budgetBits d := by
  have c : Fintype.card (Ix d) = 3^d := by simp [Ix]
  have each (i : Ix d) : (3 - if SignCount.node true i then 1/2 else 1/4 : ℝ) =
      11/4 - (if i = zeroPath d then 1/4 else 0) := by
    by_cases h : i = zeroPath d
    · rw [ite_eq_left ((onlyzero i).mpr h), ite_eq_left h]
      norm_num
    · rw [ite_eq_right (mt (onlyzero i).mp h), ite_eq_right h]
      norm_num
  simp only [each, Finset.sum_sub_distrib,Finset.sum_const,Finset.card_univ,c,
    nsmul_eq_mul, Nat.cast_pow,Nat.cast_ofNat, Finset.sum_ite_eq',Finset.mem_univ,ite_true]
  rw [budgetBits,pow_succ]
  ring

theorem block (hb : 0 < wide a) (d : ℕ) :
    width a * ((3:ℝ)^(d+1) * log 2) + (wide a - width a) * budgetBits d * log 2 ≤
      J.center (board a (Signed.one (d := d))) := by
  let f (i : Ix d) := letter (SignCount.node true i)
  have eq (x y : Block d) : Signed.one x = Signed.one y ↔
      (fun i => f i (x i)) = (fun i => f i (y i)) := by
    rw [Signed.agree,obsEq]
    simp only [funext_iff,f,letter,Subtype.mk.injEq]
  rw [price_respects J a (Equiv.refl _) (Signed.one (d:=d)) (fun x => fun i => f i (x i)) eq,
      together (A := fun i => Reps (SignCount.node true i)) J a f]
  have h := Finset.sum_le_sum (s := Finset.univ) (fun i (_ : i ∈ (Finset.univ : Finset (Ix d))) =>
    triple_price J a hb (SignCount.node true i))
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
      show Fintype.card (Ix d) = 3^d by simp [Ix], nsmul_eq_mul, Nat.cast_pow,
      Nat.cast_ofNat, ← Finset.sum_mul, ← Finset.mul_sum,aggregate] at h
  rw [pow_succ]
  exact le_trans (le_of_eq (by ring)) h

variable {d b n : ℕ}

def floorBits (d b : ℕ) : ℝ :=
    (↑(b / 3^(d+1) : ℕ):ℝ) * budgetBits d + ↑(b % 3^(d+1) : ℕ)

def packed (e : Packing d b) (x : ZMod (2^b)) :=
  (fun i => Signed.one ((e x).1 i), (e x).2)

theorem packed_bound (hb : 0 < wide a) (e : Packing d b) :
    width a * (b * log 2) + (wide a - width a) * floorBits d b * log 2 ≤
      J.center (board a (packed e)) := by
  let blk : (Slots d b → Block d) → _ := fun x j => Signed.one (x j)
  rw [price_respects J a e (packed e)
        (fun x => (blk x.1,id x.2)) (fun _ _ => Iff.rfl),
      pair J a blk (id : Tail d b → _),
      arbitrary J a _ Function.injective_id,
      repeated J a (I := Slots d b) (Signed.one (d := d))]
  have eq : (↑(b / 3^(d+1) : ℕ):ℝ) * 3^(d+1) + ↑(b % 3^(d+1) : ℕ) = b := by
    exact_mod_cast Nat.div_add_mod' b (3^(d+1))
  simp only [Slots,Tail,Fintype.card_fin,Nat.card_fin,Nat.cast_pow,Nat.cast_ofNat,log_pow]
  unfold floorBits
  linear_combination (↑(b / 3^(d+1) : ℕ):ℝ) * block J a hb d -
    width a * log 2 * eq

open Activation Activation.Extraction
variable (P R : Type) [Field P] [Field R] [IsAlgClosed P] [IsAlgClosed R]
  [CharP P 277] [CharP R 139]

theorem initial (r : ReadFrame) (hr : r.Good) (e : Packing d b) (t : Choices d b n) :
    width r.anchors * (n * (b * log 2)) + n * (rate r * floorBits d b * log 2) ≤
      J.center (board r.anchors (first P R e t)) := by
  have eq : first P R e t = (fun x => fun i => packed e (x i)) :=
    funext fun x => funext fun i => first_eq P R e t x i
  rw [eq,repeated, Fintype.card_fin,← delta]
  linear_combination (n:ℝ) * packed_bound J r.anchors (positive r hr) e

lemma seventy_four (b : ℕ) :
    floorBits 3 b = (↑(b/81 : ℕ):ℝ)*74 + ↑(b%81 : ℕ) := by
  norm_num [floorBits,budgetBits]

lemma floor_fraction (b : ℕ) : (74/81:ℝ)*b ≤ floorBits 3 b := by
  have eq : (↑(b/81 : ℕ):ℝ) * 81 + ↑(b%81 : ℕ) = b := by
    exact_mod_cast Nat.div_add_mod' b 81
  rw [seventy_four]
  linarith only [eq,Nat.cast_nonneg (α := ℝ) (b%81)]

#print axioms aggregate
#print axioms block
#print axioms packed_bound
#print axioms initial
#print axioms seventy_four
#print axioms floor_fraction
end OrbArithmetic.Spectrum
