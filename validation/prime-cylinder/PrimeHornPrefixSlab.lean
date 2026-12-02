import SexticTraceArea
import PrimeHornPrefixForms

namespace PrimeHorn.PrefixEnvelope

open Finset SuperZetaResearch.Discriminant23SplitMass SuperZetaResearch.LiuComparison

/-- Upper coefficient from the cubic data through 151 and four subsequent
green witnesses. For every other unclassified quadratic split, allow +1. -/
def upperCode (p : ℕ) : ℤ :=
  if p ≤ 151 then (if p = 23 then 0 else 1 - (cubicRootCount p : ℤ))
  else if [167,173,211,223].contains p then -2
  else if (List.range 23).any (fun r => r*r % 23 == p % 23) then 1 else 0

def slabSupport (m : ℕ) (c : ℤ) : List ℕ :=
  (primesBelow (m+1)).filter (fun p => m < 2*p && upperCode p == c)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 8000000 in
theorem upper_certificate_support (i : Fin 10) :
    slabSupport (223+i.val) 1 = [127,131,139,151,163,179,193,197] ∧
    slabSupport (223+i.val) (-2) = [167,173,211,223] := by
  revert i
  decide +kernel

private def codeCount (p : ℕ) : ℕ :=
  if hz : p = 0 then 0 else
    letI : NeZero p := ⟨hz⟩
    ((univ : Finset (ZMod p)).filter
      (fun n => n^3 - 3*n^2 - 23 = 0 ∧ n ≠ 2)).card

private theorem codeCount_eq {p : ℕ} (hp : p.Prime) :
    sexticPrimeCodeCount p = codeCount p := by
  let : NeZero p := ⟨hp.ne_zero⟩
  rw [sexticPrimeCodeCount, Nat.card_eq_fintype_card, Fintype.card_subtype,
    codeCount, dite_eq_right hp.ne_zero]

private noncomputable def codedProduct (m k : ℕ) : ℕ :=
  ∏ p ∈ (Nat.primesLE m).filter (fun p => m < 2*p ∧ codeCount p = k), p

private theorem product_eq (m k : ℕ) :
    (∏ p ∈ (Nat.primesLE m).filter (fun p => m < 2*p ∧ sexticPrimeCodeCount p = k), p)
      = codedProduct m k := by
  unfold codedProduct
  apply Finset.prod_congr _ (fun _ _ => rfl)
  apply Finset.filter_congr
  intro p hp
  rw [codeCount_eq (Nat.prime_of_mem_primesLE hp)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 8000000 in
private theorem audit_by_theta_codes (i : Fin 10) :
    codedProduct (223+i.val) 0 = 387374416178726981 ∧
    codedProduct (223+i.val) 3 = 1359408223 := by
  revert i
  decide +kernel

/-- Independent replay against the actual sextic reading on every real
cutoff in the slab. The endpoint convention is [x/2,x). -/
theorem actual_negative_on_slab {x : ℝ} (hx : 223 < x) (hu : x ≤ 233) :
    exactTraceReading (Real.log x) < 0 := by
  have hx0 : 0 < x := by linarith
  have hhi : ⌈x⌉₊ ≤ 233 := Nat.ceil_le.mpr (by exact_mod_cast hu)
  have hlo : 223 < ⌈x⌉₊ := Nat.lt_ceil.mpr (by exact_mod_cast hx)
  let i : Fin 10 := ⟨⌈x⌉₊ - 224, by omega⟩
  have hm : ⌈x⌉₊ - 1 = 223+i.val := by dsimp [i]; omega
  obtain ⟨ha,hb⟩ := audit_by_theta_codes i
  rw [exactTraceReading, Real.exp_log hx0, hm, exactTraceShell_eq_product,
    threeCycleBand, product_eq, ha, exactSplitShell_eq_product, product_eq, hb]
  apply mul_neg_of_neg_of_pos _ (Real.exp_pos _)
  push_cast
  have hlt := Real.log_lt_log (by norm_num : (0:ℝ)<387374416178726981)
    (by norm_num : (387374416178726981:ℝ)<(1359408223:ℝ)^2)
  rw [Real.log_pow] at hlt
  exact sub_neg.mpr (by simpa only [Nat.cast_ofNat] using hlt)

open MeasureTheory Set in
theorem actual_positive_volume_on_slab :
    (∫ u in Ioc (Real.log 223) (Real.log 233), max (exactTraceReading u) 0) = 0 := by
  calc
    _ = ∫ _ in Ioc (Real.log 223) (Real.log 233), (0 : ℝ) := by
      apply setIntegral_congr_fun measurableSet_Ioc
      intro u hu
      have hlo := (Real.log_lt_iff_lt_exp (by norm_num : (0:ℝ) < 223)).mp hu.1
      have hhi := (Real.le_log_iff_exp_le (by norm_num : (0:ℝ) < 233)).mp hu.2
      have hn := actual_negative_on_slab hlo hhi
      rw [Real.log_exp] at hn
      exact max_eq_right hn.le
    _ = _ := by simp

end PrimeHorn.PrefixEnvelope

#print axioms PrimeHorn.PrefixEnvelope.upper_certificate_support
#print axioms PrimeHorn.PrefixEnvelope.actual_negative_on_slab
#print axioms PrimeHorn.PrefixEnvelope.actual_positive_volume_on_slab
