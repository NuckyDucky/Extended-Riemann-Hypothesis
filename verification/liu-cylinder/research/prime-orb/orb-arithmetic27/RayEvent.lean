import RayClass

/-! ## From individual masses to counts and relative discrepancies -/
noncomputable section
namespace OrbArithmetic.Sharp
open Filter Real Finset MeasureTheory
open OAI.NumberTheory.ExtendedRiemannHypothesis Primes
open scoped Classical Topology
set_option maxHeartbeats 900000
set_option maxRecDepth 6000
set_option linter.concreteInstances false

open NumberField

variable {K : Type} [Field K] [NumberField K] [IsGalois ℚ K]
    {C : Finset (Gal(K/ℚ))} {S : Finset Prime} {w : Weight} {m E : ℝ}

def selected (C : Finset (Gal(K/ℚ))) (S : Finset Prime) := S.filter (event C)
def total (C : Finset (Gal(K/ℚ))) (S : Finset Prime) (w : Weight) :=
  ∑ p ∈ selected C S, w p

lemma event_sum (hC : Stable C) (S : Finset Prime) (w : Weight) :
    total C S w = ∑ g ∈ C, ∑ p ∈ S, mass g p * w p := by
  rw [total,selected,sum_filter,sum_comm]
  refine sum_congr rfl fun p _ => ?_
  rw [← sum_mul,indicator hC,ite_mul,one_mul,zero_mul]

def individual (K : Type) [Field K] [NumberField K] (S : Finset Prime) (w : Weight) (m E : ℝ) :=
  ∀ g : Gal(K/ℚ), |(∑ p ∈ S, mass g p * w p) - m| ≤ E

lemma total_bound (hC : Stable C) (a : individual K S w m E) :
    |total C S w - C.card*m| ≤ C.card*E := by
  rw [event_sum hC,← nsmul_eq_mul,← sum_const,← sum_sub_distrib]
  apply (abs_sum_le_sum_abs ..).trans
  exact (sum_le_sum (fun g _ => a g)).trans_eq (by rw [sum_const,nsmul_eq_mul])

lemma stable_all (K : Type) [Field K] [NumberField K] : Stable (univ : Finset (Gal(K/ℚ))) :=
  fun _ _ _ => mem_univ _

omit [IsGalois ℚ K] in
lemma Stable.compl (hC : Stable C) : Stable (Cᶜ : Finset (Gal(K/ℚ))) := by
  intro g hg u
  rw [mem_compl] at hg ⊢
  intro h
  apply hg
  simpa [mul_assoc] using hC _ h u⁻¹

lemma total_compl (hC : Stable C) (S : Finset Prime) (w : Weight) :
    total C S w + total Cᶜ S w = total (univ : Finset (Gal(K/ℚ))) S w := by
  rw [event_sum hC,event_sum hC.compl,event_sum (stable_all K),sum_add_sum_compl]

theorem relative (hC : Stable C) (a : individual K S w m E) :
    |(Module.finrank ℚ K:ℝ) * total C S w -
      C.card * total (univ : Finset (Gal(K/ℚ))) S w| ≤
        2 * C.card * (Cᶜ : Finset (Gal(K/ℚ))).card * E := by
  have card : (Module.finrank ℚ K:ℝ) = (C.card:ℝ) + (Cᶜ : Finset (Gal(K/ℚ))).card := by
    exact_mod_cast (show Module.finrank ℚ K = C.card + (Cᶜ : Finset (Gal(K/ℚ))).card by
      rw [card_add_card_compl,← Nat.card_eq_fintype_card,IsGalois.card_aut_eq_finrank])
  rw [card,← total_compl hC]
  let r : ℝ := C.card
  let s : ℝ := (Cᶜ : Finset (Gal(K/ℚ))).card
  have r0 : 0 ≤ r := Nat.cast_nonneg _
  have s0 : 0 ≤ s := Nat.cast_nonneg _
  let x := total C S w
  let y := total Cᶜ S w
  change |(r+s)*x-r*(x+y)| ≤ 2*r*s*E
  rw [show (r+s)*x-r*(x+y) = s*(x-r*m)-r*(y-s*m) by ring]
  apply (abs_sub ..).trans
  rw [abs_mul,abs_mul,abs_of_nonneg r0,abs_of_nonneg s0]
  exact (add_le_add (mul_le_mul_of_nonneg_left (total_bound hC a) s0)
    (mul_le_mul_of_nonneg_left (total_bound hC.compl a) r0)).trans_eq
      (by unfold r s;ring)

#print axioms event_sum
#print axioms total_bound
#print axioms Stable.compl
#print axioms total_compl
#print axioms relative
end OrbArithmetic.Sharp
