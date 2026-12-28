import WidthRetention

/-! ## Arbitrary selection on the entire prime range of a regular scale -/
noncomputable section
namespace OrbArithmetic.Sampling
open Filter Real Finset
open OAI.NumberTheory.ExtendedRiemannHypothesis Primes
open FieldTarget.AxisInterior
open scoped Classical Topology
set_option maxHeartbeats 1000000
set_option maxRecDepth 6000
set_option linter.concreteInstances false

variable {q : ℕ} {sa : ScaleParams} (s : Scale q sa)

def low : ℕ := s.m^2 * s.b^99
def high : ℕ := s.m^2 * s.b^101

lemma parameters (hq : q.Prime) :
    ∃ F : Frame, F.q = q ∧ F.b = s.b ∧ F.Z = low s ∧ F.q*F.D = high s := by
  have hb : s.b ∣ q^s.u := by
    rw [← s.m_pow,s.m_eq]
    exact dvd_pow_self _ (by have := sa.J_large; omega)
  obtain ⟨j,_,h⟩ := (Nat.dvd_prime_pow hq).mp hb
  have jp : 0 < j := by
    by_contra! e
    have hb := s.b_ge
    rw [h,Nat.eq_zero_of_le_zero e,pow_zero] at hb
    omega
  have qb : q ∣ s.b := by rw [h]; exact dvd_pow_self _ jp.ne'
  have big : q < low s := by
    refine ((Nat.le_of_dvd s.b_pos qb).trans s.b_le_m).trans_lt ?_
    have e : s.m < s.m^2 := by
      simpa [sq] using Nat.mul_lt_mul_of_pos_left (show 1 < s.m from s.m_ge) s.m_pos
    exact e.trans_le (Nat.le_mul_of_pos_right _ (pow_pos s.b_pos _))
  have p : q^(2*j-1+1) = s.b^2 := by
    rw [Nat.sub_add_cancel (by omega),mul_comm 2 j,pow_mul,← h]
  let F : Frame := ⟨q,s.b,low s,2*j-1,q^(2*j-1)*low s,hq,by omega,p,big,
    dvd_mul_of_dvd_right (qb.trans (dvd_pow_self _ (by decide))) _,rfl⟩
  refine ⟨F,rfl,rfl,rfl,?_⟩
  rw [F.finish]
  change s.b^2 * low s = high s
  rw [low,high]
  ring

lemma high_le : high s ≤ s.m^3 := by
  have v : s.b^101 ≤ s.m := by
    rw [s.m_eq]
    exact Nat.pow_le_pow_right s.b_pos (le_trans (by decide) sa.J_large)
  rw [high,show s.m^3=s.m^2*s.m by ring]
  exact Nat.mul_le_mul_left _ v

lemma low_eq : (s.b:ℝ) * low s = s.X := by
  rw [low,s.X_eq]
  push_cast
  ring

lemma high_eq : (high s:ℝ) = (s.b:ℝ)*s.X := by
  rw [high,s.X_eq]
  push_cast
  ring

def Phase (u : ℝ) := |u-1| ≤ 1/(4*((s.b:ℝ)*s.X))
def InRange (p : Nat.Primes) := s.X/s.b ≤ p.val ∧ (p.val:ℝ) < s.b*s.X

/-- The chosen subset works simultaneously at every phase. Both the fundamental
band and its core see exactly the same primes. No analytic price assumption. -/
theorem choose_primes (hq : q.Prime) (S : Nat.Primes → Prop) :
    ∃ T C : Band, RegularL s.b s.m q T C ∧ T.card ≤ s.m^3 ∧
    ∀ u, Phase s u → ∀ p : Nat.Primes,
      (p ∈ T.primes (u/s.X) ↔ InRange s p ∧ S p) ∧
      (p ∈ C.primes (u/s.X) ↔ InRange s p ∧ S p) := by
  obtain ⟨F,hq',hb,hz,hd⟩ := parameters s hq
  have d := hd.trans_le (high_le s)
  obtain ⟨T,C,reg,count,read⟩ := F.regular s.m_ge (hb.trans_le s.b_le_m) d S
  rw [hb,hq'] at reg
  refine ⟨T,C,reg,(count.trans_le (Nat.sub_le ..)).trans d,fun u hu p => ?_⟩
  have d' : (F.q:ℝ)*F.D = s.b*s.X := by
    rw [← high_eq]
    exact_mod_cast hd
  have n : F.Near u := by unfold Frame.Near;rw [d'];exact hu
  have tgt : F.Target p ↔ InRange s p := by
    have b : 0 < (s.b:ℝ) := by exact_mod_cast s.b_pos
    have eq : s.X/s.b = (low s:ℝ) := by rw [← low_eq]; field_simp
    rw [Frame.Target,InRange,eq,hz,hd,← high_eq]
    exact_mod_cast Iff.rfl
  have r := read u n p
  rw [Frame.atPrime,hb,hz,low_eq,tgt] at r
  rw [T.mem_primes,C.mem_primes]
  exact r

#print axioms parameters
#print axioms high_le
#print axioms choose_primes
end OrbArithmetic.Sampling
