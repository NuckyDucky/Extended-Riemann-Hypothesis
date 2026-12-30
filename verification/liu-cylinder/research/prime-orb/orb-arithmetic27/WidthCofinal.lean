import WidthPhases
import WidthMaximum

/-! ## Arbitrarily large examples at a fixed dilation parameter -/
noncomputable section
namespace OrbArithmetic.Peak
open Filter Real Finset NumberField
open OAI.NumberTheory.ExtendedRiemannHypothesis Primes
open OrbArithmetic.Points OrbArithmetic.Sharp OrbArithmetic.Varying
open scoped Classical Topology
set_option maxHeartbeats 1000000
set_option maxRecDepth 6000
set_option linter.concreteInstances false

open OrbArithmetic.Sampling

variable {q J : ℕ} {sa : ScaleParams}

def Testable (s : Scale q sa) : Prop :=
  s.H.carrier = Set.Icc (1/(s.b:ℝ)) (s.b:ℝ) ∧ s.L.card ≤ s.m^3 ∧ Saturated s

theorem example_scale (hp : q.Prime) (hq : 1 ≤ log q) (hj : 100000 ≤ J)
    (n : ℕ) (hn : 0 < n) :
    ∃ t : Scale q (params q J hq hj), t.b = q^n ∧ Testable t := by
  let b := q^n
  have qb : q ≤ b := by simpa using Nat.pow_le_pow_right hp.pos hn
  have two : 2 ≤ b := hp.two_le.trans qb
  have bp := hp.pos.trans_le qb
  have m8 : 8 ≤ b^J := by
    have e := (Nat.pow_le_pow_left two 3).trans (Nat.pow_le_pow_right bp
      (by omega : 3 ≤ J))
    exact e
  have bm : b ≤ b^J := by
    simpa using Nat.pow_le_pow_right bp (by omega : 1 ≤ J)
  have q1 : 1 < (q:ℝ) := by exact_mod_cast hp.one_lt
  let L := Band.single zero_lt_one q1
  have fund : L.Fundamental q := Band.fundamental_single _ _ q1 (by simp)
  have dom : L.carrier ⊆ Set.Icc (1/(b:ℝ)) b := by
    rw [show L = Band.single zero_lt_one q1 from rfl,Band.carrier_single]
    exact Set.Icc_subset_Icc (by
      have t : (1:ℝ) ≤ b := by exact_mod_cast bp
      simpa using one_div_le_one_div_of_le zero_lt_one t) (by exact_mod_cast qb)
  obtain ⟨C,reg⟩ := Varying.regular two m8 bm L fund dom
    (by rw [show L = Band.single zero_lt_one q1 from rfl,Band.card_single]
        exact pow_pos (pow_pos bp _) _)
  obtain ⟨H,hr,full⟩ := all_phases hq hj hn
  let s : Scale q (params q J hq hj) :=
    ⟨b,b^J,n*J,two,rfl,(pow_mul q n J).symm,L,C,H,reg,hr⟩
  obtain ⟨t,hb,_,hH,card,sat⟩ := attain s hp
  exact ⟨t,hb,by rw [hH,hb];exact full,card,sat⟩

theorem cofinal (hp : q.Prime) (hq : 1 ≤ log q) (hj : 100000 ≤ J) :
    ∃ᶠ s in Scale.large q (params q J hq hj), Testable s := by
  intro h
  rw [Scale.large,eventually_comap] at h
  obtain ⟨n,hn,t⟩ := ((eventually_gt_atTop 0).and
    ((tendsto_pow_atTop_atTop_of_one_lt hp.one_lt).eventually h)).exists
  obtain ⟨s,hb,p⟩ := example_scale hp hq hj n hn
  exact t s hb p

#print axioms example_scale
#print axioms cofinal
end OrbArithmetic.Peak
