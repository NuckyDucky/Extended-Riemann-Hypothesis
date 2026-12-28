import ResidualPacket
import ResidualProtocol
import ResidualOffer
import ResidualOrdinary

/-! ## The grouped message criterion with bounded extra arithmetic access

Uses the OpenAI math plane and price API, revision
0a7d702ba75db81ba09de7600adeefcd637588c1, Apache-2.0.
-/
noncomputable section
namespace OrbArithmetic.Residual
open Filter Real NumberField FieldTarget MeasureTheory
open OAI.NumberTheory.Transcendence.Tensor OAI.NumberTheory.Transcendence.Arith
open OAI.NumberTheory.ExtendedRiemannHypothesis
open Primes Activation Activation.Extraction
open OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror (reflY reflY_zero reflY_one reflY_symm reflY_reflY reflY_eq)
open scoped Classical RealInnerProductSpace Topology
set_option linter.concreteInstances false
set_option maxRecDepth 5000
set_option maxHeartbeats 950000

variable {K : Type} [Field K] [NumberField K] {Q : DigitPrime K} {sa : ScaleParams}
  {s : Scale Q.q sa} {E ι X : Type} {n C : ℕ} {V : View Plane E}
  {a : ι → Low Q E} {y : Fin n → E → 𝓞 K}

variable {F κ : Type} {W : View Plane F} {b : κ → Low Q F} {z : Fin n → F → 𝓞 K}

open OrbArithmetic.Channel
variable {T Y : Type} {G : ColdPrice K} {J : ColdPrice (ZMod Q.q)}

open OrbArithmetic.Cylinders (Words)
open OrbArithmetic.Single (Picks)
open OrbArithmetic.Signed (Packing)
variable [Fintype E] [Fintype ι] {b M r : ℕ} {α B L : ℝ}
variable (P : Type) [Field P] [IsAlgClosed P] [CharP P 277]

theorem fits (hm : 0 < M) (hB : 0 ≤ B) (ha : 0 < α) (ha' : α ≤ 1)
    (e : Packing 3 (81*(b*r))) (t : Picks 3 (81*(b*r)) n)
    {z : E → Words (81*(b*r)) n}
    (price : ∀ m, 0 < m → Priced G J V a n z (idle _) (Single.first P e t) m L)
    (small : groupSize b ≤ M) :
    Offered G J V a n z (idle _) (Single.first P e t) (M^(r*n)) α B := by
  have mpos := pow_pos hm (r*n)
  have hpos := mpos.trans_le (le_effective ha ha' _)
  have up := (randomized_price mpos ha ha' (price _ hpos)).1
  rw [supplied,grouped,units_small hpos (by unfold groupSize; positivity)
    ((Nat.pow_le_pow_left small _).trans (le_effective ha ha' _))] at up
  exact up.mono (by simpa [bill] using hB)

theorem success_bound (e : Packing 3 (81*(b*r))) (t : Picks 3 (81*(b*r)) n)
    {z : E → Words (81*(b*r)) n}
    (lift : ∀ U, Extension G J V a n B U →
      Nonempty (Lift (key U) z (2 * factor n (L+B))))
    (h : Offered G J V a n z (idle _) (Single.first P e t) (M^(r*n)) α B) :
    α * (groupSize b : ℝ)^(r*n) ≤ 2 * factor n (L+B) * (M:ℝ)^(r*n) := by
  obtain ⟨U,ext,_,R,_,p,c,ok,hp,read,win⟩ := h
  obtain ⟨q⟩ := lift U ext
  rw [← grouped_real]
  refine plain P q (mul_pos (by norm_num) (factor_pos ..)).le e (fun _ _ => t) hp c ok
    (fun i u v hu hv hfirst hg hc => read i u v hu hv (Prod.ext hg hfirst) hc)
    (fun i => ?_) (fun u _ => win u)
  have hc : Nat.card (Set.range (c i)) ≤ M^(r*n) := by
    rw [Nat.card_coe_set_eq]
    exact (Set.ncard_le_ncard (Set.subset_univ _)).trans (by simp)
  exact_mod_cast hc

theorem threshold (hm : 0 < M) (hB : 0 ≤ B) (ha : 0 < α) (ha' : α ≤ 1)
    (e : Packing 3 (81*(b*r))) (t : Picks 3 (81*(b*r)) n)
    {z : E → Words (81*(b*r)) n}
    (price : ∀ m, 0 < m → Priced G J V a n z (idle _) (Single.first P e t) m L)
    (lift : ∀ U, Extension G J V a n B U →
      Nonempty (Lift (key U) z (2 * factor n (L+B))))
    (gap : M < groupSize b →
      2 * factor n (L+B) * (M:ℝ)^(r*n) < α * (groupSize b:ℝ)^(r*n)) :
    Offered G J V a n z (idle _) (Single.first P e t) (M^(r*n)) α B ↔ groupSize b ≤ M :=
  ⟨fun h => le_of_not_gt fun hs => (not_lt_of_ge (success_bound P e t lift h)) (gap hs),
   fits P hm hB ha ha' e t price⟩

#print axioms fits
#print axioms success_bound
#print axioms threshold
end OrbArithmetic.Residual
