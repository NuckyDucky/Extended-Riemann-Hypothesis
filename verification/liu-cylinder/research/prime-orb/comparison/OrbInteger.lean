import OrbDescent
import OrbSpacing
import OrbTight

/-!
# Integer separation in every sufficiently large power interval

Fixed constants work on every late interval and every residue class of
the binary exponent. The separation result has no price existence or
analytic prime estimate as a premise. Its support includes the historical
host, separators, crossing calculus and finite geometry.
-/

noncomputable section
namespace PrimeOrb.Integer
open Filter FieldTarget FieldTarget.CylinderTest
open OAI.NumberTheory.Transcendence.Tensor.Diagonal
open PrimeOrb.Schedule PrimeOrb.Descent

set_option linter.concreteInstances false
set_option exponentiation.threshold 6100
set_option maxHeartbeats 1600000
set_option maxRecDepth 6500

theorem lattice :
    ∃ C D J : ℕ, 0 < D ∧ 0 < J ∧ Spacing.Frequent (fun k => Tests C D (2^k/J)) := by
  obtain ⟨a,ha,hsz⟩ := choose_parameter (Two.size+1)
  obtain ⟨K,hK,fail⟩ := Tight.windows a ha hsz
  let M := 12000*K+3
  let p := parameters a ha K M hK
  obtain ⟨C,D,hD,h⟩ := failed_patch K p.L p.H
  obtain ⟨u,hu⟩ := eventually_atTop.mp h
  refine ⟨C,D,divisor K,hD,Nat.succ_pos _,?_⟩
  unfold Spacing.Frequent
  filter_upwards [fail M, eventually_ge_atTop u] with T bad late
  obtain ⟨k,lo,hi,res,no⟩ := Tight.bounded p T bad
  have large : u ≤ 2^k := (show u ≤ k by omega).trans Nat.lt_two_pow_self.le
  exact ⟨k,lo,hi,res,hu _ large no⟩

theorem rational :
    ∃ C D J : ℕ, 0 < D ∧ 0 < J ∧ ∀ a b : ℕ, 1015*b < 187*a →
      ∀ᶠ Y : ℕ in atTop, ∀ c : ℕ, ∃ k, k % 12 = c % 12 ∧
        Tests C D (2^k/J) ∧ Y ≤ 2^k/J ∧ (2^k/J)^b ≤ Y^a := by
  obtain ⟨C,D,J,hD,hJ,h⟩ := lattice
  exact ⟨C,D,J,hD,hJ,Spacing.transfer h J hJ⟩

theorem seventh :
    ∃ C D J : ℕ, 0 < D ∧ 0 < J ∧
      ∀ᶠ Y : ℕ in atTop, ∀ c : ℕ, ∃ k q : ℕ, k % 12 = c % 12 ∧ q = 2^k/J ∧
        Y ≤ q ∧ q^7 ≤ Y^38 ∧ Tests C D q ∧ ¬ RootedPrice.Fit (C+5) D q := by
  obtain ⟨C,D,J,hD,hJ,h⟩ := rational
  refine ⟨C,D,J,hD,hJ,?_⟩
  filter_upwards [h 38 7 (by decide), eventually_gt_atTop 0] with Y hit hy c
  obtain ⟨k,hk,test,lo,hi⟩ := hit c
  exact ⟨k,_,hk,rfl,lo,hi,test,blocks (hy.trans_le lo) test⟩

theorem sixth :
    ∃ C D : ℕ, 0 < D ∧
      ∀ᶠ Y : ℕ in atTop, ∃ q, Y ≤ q ∧ q ≤ Y^6 ∧ Tests C D q := by
  obtain ⟨C,D,J,hD,_,h⟩ := rational
  refine ⟨C,D,hD,?_⟩
  filter_upwards [h 6 1 (by decide)] with Y hit
  obtain ⟨k,_,test,lo,hi⟩ := hit 0
  rw [pow_one] at hi
  exact ⟨_,lo,hi,test⟩

theorem separation : Separation := by
  obtain ⟨C,D,hD,h⟩ := sixth
  refine ⟨C,D,hD,?_⟩
  intro away
  obtain ⟨u,hu⟩ := eventually_atTop.mp away
  obtain ⟨Y,hit,late⟩ := (h.and (eventually_ge_atTop u)).exists
  obtain ⟨q,lo,_,ok⟩ := hit
  exact hu q (late.trans lo) ok

theorem obstruction : RootedPrice.Obstruction :=
  block separation

end PrimeOrb.Integer
end
#print axioms PrimeOrb.Integer.lattice
#print axioms PrimeOrb.Integer.rational
#print axioms PrimeOrb.Integer.seventh
#print axioms PrimeOrb.Integer.sixth
#print axioms PrimeOrb.Integer.separation
#print axioms PrimeOrb.Integer.obstruction
