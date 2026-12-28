import WidthAny
import WidthFragment

/-! ## The exact image of the single-position measurement -/
noncomputable section
namespace OrbArithmetic.Peak
open Filter Real Finset NumberField
open OAI.NumberTheory.ExtendedRiemannHypothesis Primes
open OrbArithmetic.Points OrbArithmetic.Sharp OrbArithmetic.Varying
open scoped Classical Topology
set_option maxHeartbeats 1000000
set_option maxRecDepth 6000
set_option linter.concreteInstances false

variable {K : Type} [Field K] [NumberField K] {q : ℕ} {sa : ScaleParams} {s : Scale q sa}

open OrbArithmetic.Sampling
open scoped Classical

def span (s : Scale q sa) := betweenPrimes (s.X/s.b) (s.b*s.X)

lemma mem_span (s : Scale q sa) {p : Nat.Primes} : p ∈ span s ↔ InRange s p := by
  have b : 0 < (s.b:ℝ) := by exact_mod_cast s.b_pos
  exact between_iff (div_pos s.X_pos b) (mul_pos b s.X_pos)

lemma phase_at (s : Scale q sa) : Phase s 1 := by
  have b := s.b_pos
  have x := s.X_pos
  rw [Phase,sub_self,abs_zero]
  positivity

lemma phase_inside (s : Scale q sa) {u : ℝ} (hu : Phase s u) :
    1/(s.b:ℝ) ≤ u ∧ u ≤ s.b := by
  have b : (2:ℝ) ≤ s.b := by exact_mod_cast s.b_ge
  have m : (2:ℝ) ≤ s.m := by exact_mod_cast s.m_ge
  have b1 : (1:ℝ) ≤ s.b := by linarith
  have m1 : (1:ℝ) ≤ s.m := by linarith
  have x : 1 ≤ s.X := one_le_mul_of_one_le_of_one_le (one_le_pow₀ m1) (one_le_pow₀ b1)
  have e := abs_le.mp (hu.trans (one_div_le_one_div_of_le (by norm_num : (0:ℝ) < 4)
    (show (4:ℝ) ≤ 4*(s.b*s.X) by linarith only [one_le_mul_of_one_le_of_one_le b1 x])))
  have l := one_div_le_one_div_of_le (by norm_num : (0:ℝ)<2) b
  constructor <;> linarith only [l,e,b]

lemma contained (s : Scale q sa) (hq : q.Prime) {u : ℝ} (hu : Phase s u)
    (T : Band) (sub : T.carrier ⊆ Set.Icc (1 / (s.b:ℝ)) (s.b:ℝ)) :
    T.primes (u/s.X) ⊆ span s := by
  obtain ⟨F,_,hb,hz,hd⟩ := parameters s hq
  have d' : (F.q:ℝ)*F.D = s.b*s.X := by
    rw [← high_eq]; exact_mod_cast hd
  have n : F.Near u := by unfold Frame.Near;rw [d'];exact hu
  intro p hp
  have mem : F.atPrime u p ∈ Set.Icc (1/(F.b:ℝ)) (F.b:ℝ) := by
    rw [Frame.atPrime,hb,hz,low_eq]
    exact sub (T.mem_primes.mp hp)
  have target := n.target mem
  rw [Frame.Target,hz,hd] at target
  have b : 0 < (s.b:ℝ) := by exact_mod_cast s.b_pos
  rw [mem_span,InRange,show s.X / s.b = (low s:ℝ) by rw [← low_eq];field_simp,← high_eq]
  exact_mod_cast target

def Reads (s : Scale q sa) (S : Finset Nat.Primes) : Prop :=
  ∀ u, Phase s u → s.L.primes (u/s.X) = S ∧ s.core.primes (u/s.X) = S

/-- Keep every scale parameter and the entire dilation band H unchanged. -/
theorem realize (s : Scale q sa) (hq : q.Prime) (S : Finset Nat.Primes) (sub : S ⊆ span s) :
    ∃ t : Scale q sa, t.b = s.b ∧ t.m = s.m ∧ t.H = s.H ∧
      t.L.card ≤ t.m^3 ∧ Reads t S := by
  obtain ⟨L,C,reg,cap,read⟩ := choose_primes s hq (fun p => p ∈ S)
  refine ⟨{s with L := L,core := C,regL := reg},rfl,rfl,rfl,cap,?_⟩
  intro u hu
  change L.primes (u/s.X) = S ∧ C.primes (u/s.X) = S
  have exactS (p : Nat.Primes) : InRange s p ∧ p ∈ S ↔ p ∈ S :=
    and_iff_right_of_imp (fun hp => (mem_span s).mp (sub hp))
  exact ⟨Finset.ext (fun p => (read _ hu p).1.trans (exactS _)),
    Finset.ext (fun p => (read _ hu p).2.trans (exactS _))⟩

#print axioms contained
#print axioms realize
end OrbArithmetic.Peak
