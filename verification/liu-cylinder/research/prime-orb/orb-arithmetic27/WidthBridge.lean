import RayChebotarev

/-! ## From prime tests to both forms of the counting theorem

The last steps reuse the arguments of RayTransfer, RayClose, RayBoot, RayResult,
RayExtend, RayCount and RayChebotarev with the needed input made explicit.
-/
noncomputable section
namespace OrbArithmetic.Sharp.FromWindows
open Filter Real Finset MeasureTheory
open OAI.NumberTheory.ExtendedRiemannHypothesis Primes
open scoped Classical Topology
set_option maxHeartbeats 900000
set_option maxRecDepth 6000
set_option linter.concreteInstances false

open Points NumberField

variable {K : Type} [Field K] [NumberField K]

def Testing (K : Type) [Field K] [NumberField K] : Prop :=
  ∀ Q : DigitPrime K, 1000000 ≤ Q.q →
    ∃ (P : ℕ) (W : ℝ), 100 ≤ P ∧ 0 < W ∧
      ∀ R : ℝ, 0 ≤ R → ∀ᶠ T : ℝ in atTop, control K (log Q.q) T R W (loss P T)

theorem delayed_from [IsGalois ℚ K] (test : Testing K) (Q : DigitPrime K) (hq : 1000000 ≤ Q.q) :
    ∃ M : ℕ, 100 ≤ M ∧ ∀ᶠ T : ℝ in atTop, ∀ Z : ℝ, 1 ≤ Z →
      earlier K M (log Q.q) Z T → windowRate K M (log Q.q) Z T := by
  let h := log Q.q
  have hh : 1 ≤ h := h_one Q hq
  obtain ⟨P,W,hp,hw,cap⟩ := test Q hq
  let R := 4*W+h
  have r : h ≤ R := by unfold R;linarith only [hw]
  have r0 := zero_lt_one.trans_le (hh.trans r)
  obtain ⟨N,A,d⟩ := choose_width (zero_lt_one.trans_le hh) r0
  obtain ⟨X,ok⟩ := eventually_atTop.1 (parity_lower K)
  refine ⟨P+3,by omega,?_⟩
  filter_upwards [late hh,tendsto_log_atTop.eventually (eventually_ge_atTop A),
    cap R r0.le,eventually_ge_atTop (X+R+A),
    eventually_ge_atTop (5*fee K (expense K N R A) (gain N)+1)] with T s al ctrl x room Z z past g
  have enough : valid K (T-R-A) := fun v hv => ok v (by linarith only [x,hv])
  have ref := anchor s d (by omega : 1 ≤ P) al enough z past
  have e := loss_pos P s.st
  have pay := mul_nonneg (mul_nonneg (expense_nn (K := K) (N := N) (R := R) d.ap.le)
    (zero_le_one.trans z)) e.le
  have wide : 4*W < R := by unfold R; linarith only [hh]
  exact (pointwise s (d.base s al) (by linarith only [d.wide,al,r0]) r e pay hw wide
    ctrl ref g).trans (absorb s hp z d.gp room)

theorem window_from [IsGalois ℚ K] (test : Testing K) (Q : DigitPrime K) (hq : 1000000 ≤ Q.q) :
    ∃ (M : ℕ) (Z : ℝ), 100 ≤ M ∧ 1 ≤ Z ∧
      ∀ t : ℝ, windowRate K M (log Q.q) Z t := by
  obtain ⟨M,m,bound⟩ := delayed_from test Q hq
  obtain ⟨X,hX⟩ := eventually_atTop.mp bound
  obtain ⟨Z,z,base⟩ := start_rate K (zero_le_one.trans (h_one Q hq)) M X
  exact ⟨M,Z,m,z,propagate base (fun t ht => hX t ht Z z)⟩

theorem intervals_from (K : Type) [Field K] [NumberField K] [IsGalois ℚ K] (test : Testing K) :
    ∃ (M : ℕ) (B : ℝ), 100 ≤ M ∧ 1 ≤ B ∧
      ∀ x ≥ beginAt M, intervalsAt K M B x := by
  obtain ⟨Q,q⟩ := hasDigitPrimes K 1000000
  obtain ⟨D,d⟩ := hasDigitPrimes K Q.q
  obtain ⟨m,A,mh,a,first⟩ := window_from test Q q.le
  obtain ⟨n,B,nh,b,second⟩ := window_from test D (q.trans d).le
  let Z := max A B
  have z := a.trans (le_max_left A B)
  have irr := irrational_logs Q.prime_q D.prime_q d.ne
  refine ⟨max m n,10*Z,mh.trans (le_max_left ..),by unfold Z;linarith only [z],?_⟩
  intro x hx y xy g
  have one := from_rate g first (le_max_left m n) a (le_max_left A B)
  have two := from_rate g second (le_max_right m n) b (le_max_right A B)
  have e := uniform_tail one two (zero_le_one.trans z) (h_one Q q.le) (h_one D (q.trans d).le)
    irr (residual_order g) hx xy
  rw [residual_sub] at e
  exact e

theorem global_from (K : Type) [Field K] [NumberField K] [IsGalois ℚ K] (test : Testing K) :
    ∃ (M : ℕ) (C : ℝ), 100 ≤ M ∧ 1 ≤ C ∧
      ∀ x ≥ (1:ℝ)/2, intervalsAt K M C x := by
  obtain ⟨M,B,m,b,h⟩ := intervals_from K test
  obtain ⟨C,c,cap⟩ := absorb_compact K M b (beginAt_one M) h
  exact ⟨M,C,m,c,cap⟩

theorem primes_from (K : Type) [Field K] [NumberField K] [IsGalois ℚ K] (test : Testing K) :
    ∃ (M : ℕ) (C : ℝ), 100 ≤ M ∧ 1 ≤ C ∧ ∀ X ≥ (2:ℝ), ∀ Y ≥ X, Both K M C X Y := by
  obtain ⟨M,B,m,b,cap⟩ := global_from K test
  exact ⟨M,2*B,m,by linarith only [b],fun _ x _ xy => both_of_bound m b cap x xy⟩

theorem classes_from (K : Type) [Field K] [NumberField K] [IsGalois ℚ K] (test : Testing K) :
    ∃ (M : ℕ) (A : ℝ), 100 ≤ M ∧ 1 ≤ A ∧
      (∀ X ≥ (2:ℝ), ∀ Y ≥ X, ClassEstimate K (betweenPrimes X Y) (Y-X)
         (∫ v in X..Y, 1/log v) (A*√Y*log Y^M) (A*√Y*log Y^(M-1))) ∧
      ∀ Y ≥ (3:ℝ), ClassEstimate K (through Y) Y (Li Y)
         ((A+3)*√Y*log Y^M) ((A+3)*√Y*log Y^(M-1)) := by
  obtain ⟨M,A,m,a,t⟩ := primes_from K test
  exact ⟨M,A,m,a,fun X x Y y => collect (t X x Y y),fun Y y =>
    collect (at_edge m y (t 2 le_rfl Y (by linarith only [y])))⟩

#print axioms delayed_from
#print axioms window_from
#print axioms intervals_from
#print axioms global_from
#print axioms primes_from
#print axioms classes_from
end OrbArithmetic.Sharp.FromWindows
