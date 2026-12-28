import RayCount

/-! ## The ordinary closed upper endpoint from the first rational prime -/
noncomputable section
namespace OrbArithmetic.Sharp
open Filter Real Finset MeasureTheory
open OAI.NumberTheory.ExtendedRiemannHypothesis Primes
open scoped Classical Topology
set_option maxHeartbeats 900000
set_option maxRecDepth 6000
set_option linter.concreteInstances false

open NumberField
variable {K : Type} [Field K] [NumberField K] {Y : ℝ}

def through (Y : ℝ) := upTo (log Y)

lemma through_iff {p : Prime} (y : 0 < Y) : p ∈ through Y ↔ (p.val:ℝ) ≤ Y := by
  rw [through,mem_upTo,loc,log_le_log_iff (ppos p) y]

lemma edge {w : Weight} {A : ℝ} (Y : ℝ) (hA : 0 ≤ A)
    (cap : ∀ p, loc p = log Y → |w p| ≤ A) :
    |(∑ p ∈ through Y, w p) - ∑ p ∈ betweenPrimes 2 Y, w p| ≤ A := by
  have lo : lower (log 2) = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro p h
    exact (mem_lower.mp h).not_ge (log_le_log (by norm_num)
      (by exact_mod_cast p.property.two_le))
  have sub : lower (log Y) ⊆ through Y := fun _ h => mem_upTo.mpr (mem_lower.mp h).le
  let D := through Y \ lower (log Y)
  have eq : ∀ p ∈ D, loc p = log Y := by
    intro p hp
    rw [Finset.mem_sdiff,through,mem_upTo,mem_lower,not_lt] at hp
    exact le_antisymm hp.1 hp.2
  have one : D.card ≤ 1 := by
    rw [card_le_one]
    intro p hp q hq
    have e := (eq p hp).trans (eq q hq).symm
    apply Subtype.ext
    have a : (p.val:ℝ) = q.val := by
      rw [← exp_log (ppos p),← exp_log (ppos q)]
      exact congrArg exp e
    exact_mod_cast a
  rw [betweenPrimes,lo,sdiff_empty,← sum_sdiff_eq_sub sub]
  apply (abs_sum_le_sum_abs ..).trans
  apply (sum_le_sum (fun p hp => cap p (eq p hp))).trans
  rw [sum_const,nsmul_eq_mul]
  exact mul_le_of_le_one_left hA (by exact_mod_cast one)

lemma slack {v x z r C H : ℝ} (base : |x-z| ≤ C*H)
    (edge' : |v-x| ≤ H) (delta : |z-r| ≤ 2*H) :
    |v-r| ≤ (C+3)*H := by
  rw [abs_le] at *
  constructor <;> linarith only [base.1,base.2,edge'.1,edge'.2,delta.1,delta.2]

def ClosedBoth (K : Type) [Field K] [NumberField K] (M : ℕ) (C Y : ℝ) : Prop :=
  ∀ g : Gal(K/ℚ),
    |(∑ p ∈ through Y, thetaWeight g p) - Y / Module.finrank ℚ K| ≤ C*√Y*log Y^M ∧
    |(∑ p ∈ through Y, mass g p) - Li Y / Module.finrank ℚ K| ≤ C*√Y*log Y^(M-1)

lemma at_edge {M : ℕ} {C : ℝ} (m : 100 ≤ M) (y : 3 ≤ Y) (a : Both K M C 2 Y) :
    ClosedBoth K M (C+3) Y := by
  intro g
  have l : 1 ≤ log Y := (le_log_iff_exp_le (by linarith only [y])).mpr (exp_one_lt_three.le.trans y)
  have s : 1 ≤ √Y := Real.one_le_sqrt.mpr (by linarith only [y])
  have d : (1:ℝ) ≤ Module.finrank ℚ K := by
    exact_mod_cast (show 0 < Module.finrank ℚ K from Module.finrank_pos)
  have H : log Y ≤ √Y*log Y^M :=
    (show log Y ≤ log Y^M by
      simpa only [pow_one] using pow_le_pow_right₀ l (show 1 ≤ M by omega)).trans
        (le_mul_of_one_le_left (zero_le_one.trans (one_le_pow₀ l)) s)
  have U : 1 ≤ √Y*log Y^(M-1) := one_le_mul_of_one_le_of_one_le s (one_le_pow₀ l)
  obtain ⟨b,c⟩ := a g
  rw [mul_assoc] at b c
  rw [mul_assoc,mul_assoc]
  constructor
  · refine slack b ((edge Y (zero_le_one.trans l) ?_).trans H) ?_
    · intro p hp
      rw [thetaWeight,← show loc p = log p.val from rfl,hp,abs_of_nonneg
        (mul_nonneg (mass_nonneg g p) (zero_le_one.trans l))]
      exact mul_le_of_le_one_left (zero_le_one.trans l) (mass_le_one g p)
    · rw [← sub_div,show Y-2-Y = -2 by ring,neg_div,abs_neg,abs_of_nonneg
        (div_nonneg (by norm_num) (zero_le_one.trans d))]
      exact (div_le_self (by norm_num : (0:ℝ) ≤ 2) d).trans (by linarith only [l,H])
  · refine slack c ((edge Y zero_le_one ?_).trans U) ?_
    · intro p _
      rw [abs_of_nonneg (mass_nonneg ..)]
      exact mass_le_one ..
    · rw [Li,sub_self,abs_zero]
      linarith only [U]

theorem closed_primes (K : Type) [Field K] [NumberField K] [IsGalois ℚ K] :
    ∃ (M : ℕ) (C : ℝ), 100 ≤ M ∧ 1 ≤ C ∧ ∀ Y ≥ (3:ℝ), ClosedBoth K M C Y := by
  obtain ⟨M,C,m,c,t⟩ := prime_intervals K
  exact ⟨M,C+3,m,by linarith only [c],fun Y y =>
    at_edge m y (t 2 le_rfl Y (by linarith only [y]))⟩

#print axioms through_iff
#print axioms edge
#print axioms at_edge
#print axioms closed_primes
end OrbArithmetic.Sharp
