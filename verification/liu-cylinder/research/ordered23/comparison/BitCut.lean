import BitPrice
import Mathlib.Analysis.Complex.ExponentialBounds
/- For an empty low family only the last spectrum is used.
Definitions from OpenAI math Activation/Transfer/Defs, Apache-2.0. -/
import Fine
import AxisLayerDensity
import CylinderCeiling
import MultiGrid
import RecoveredView
noncomputable section
namespace Orbit23
open OAI.NumberTheory.ExtendedRiemannHypothesis
open OAI.NumberTheory.ExtendedRiemannHypothesis.Activation
open OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.High
open NumberField Primes OAI.NumberTheory.Transcendence.Tensor
open scoped Classical

open Filter Real FieldTarget AggregateReceiver SuperZetaResearch.Discriminant23SplitMass
local notation "K" => Discriminant23GaloisField

namespace Bit
variable {Q : DigitPrime K} {P : ScaleParams} {k : Type} [Field k] {n m : ℕ}

def reset (A : SpectralAlgebra k m) (hn : 0 < n) : SpectralAlgebra k n where
  carrier := A
  spec i x := if i = 0 then ∅ else A.spec m x
  isClosed_spec i x := by split; exact isClosed_empty; exact A.isClosed_spec _ _
  spec_bot x := by simp
  spec_mono := by
    intro i j h x
    by_cases a : i = 0
    · simp [a]
    simp [a,show j ≠ 0 by omega]
  spec_subset_last i := by simp [hn.ne']; split <;> simp
  spec_last_eq_empty := by simp [hn.ne',A.spec_last_eq_empty]
  spec_one_subset := by simpa only [ite_eq_right hn.ne'] using A.spec_one_subset
  spec_add i x y := by
    by_cases a : i = 0
    · simp [a]
    simpa only [ite_eq_right a] using A.spec_add m x y
  spec_smul_subset i c x := by
    by_cases a : i = 0
    · simp [a]
    simpa only [ite_eq_right a] using A.spec_smul_subset m c x
  product := by
    intro i x y w h
    by_cases a : i = 0
    · simp [a] at h
    rw [ite_eq_right a] at h
    obtain ⟨u,v,b,c,r,s,t,_⟩ := A.product h
    refine ⟨u,v,0,0,r,?_,?_,by omega,by omega,by omega⟩
    · exact A.spec_subset_last _ s
    · exact A.spec_subset_last _ t
  split u b := by
    obtain ⟨l,r,eq,hl,hr⟩ := A.split u b
    refine ⟨l,r,eq,fun i x => ?_,fun i x => ?_⟩
    · by_cases a : i=0
      · simp [a]
      simpa only [ite_eq_right a] using hl m x
    · by_cases a : i=0
      · simp [a]
      simpa only [ite_eq_right a] using hr m x

theorem core (s : Scale Q.q P) : s.core.carrier.Nonempty := by
  have a : (2:ℝ) ≤ Q.q := by exact_mod_cast Q.prime_q.two_le
  have b : (2:ℝ) ≤ s.m := by exact_mod_cast s.m_ge
  have c : 1/(s.m:ℝ)^3 ≤ 1/(2:ℝ)^3 := by gcongr
  have pos : 0 < s.core.logLength := by
    linarith only [log_le_log (by norm_num) a,c,log_two_gt_d9,s.regL.core_length]
  obtain ⟨i,hi⟩ := Finset.ne_empty_iff_nonempty.mp
    (show s.core.intervals ≠ ∅ by intro e; simp [Band.logLength,e] at pos)
  exact ⟨i.1,s.core.interval_subset hi ⟨le_rfl,(s.core.lt _ hi).le⟩⟩

def UnitTest (Q : DigitPrime K) (d : 𝓞 K) : Prop :=
  ∀ {F : Type} [Field F] {A : SpectralAlgebra F 1} (t : CoreTest K A Bool),
    (Q.q : F) ≠ 0 → t.Available ⊥ → ∀ w : Momentum, w.s = 1 →
      ¬ A.Pass 1 (t.eval bit) w → t.red d = 0

def changeCut {A : SpectralAlgebra k m} (t : CoreTest K A Bool) (hn : 0 < n) :
    CoreTest K (reset A hn) Bool := ⟨t.red,t.φ⟩

theorem cut_pass {A : SpectralAlgebra k m} (t : CoreTest K A Bool) (hn : 0 < n)
    (w : Momentum) : (reset A hn).Pass n ((changeCut t hn).eval bit) w ↔
      A.Pass m (t.eval bit) w := by
  change w ∉ (if n = 0 then ∅ else A.spec m (t.eval bit)) ↔ _
  rw [ite_eq_right hn.ne']
  rfl

theorem cut_available {A : SpectralAlgebra k m} {t : CoreTest K A Bool}
    (av : t.Available ⊥) (hn : 0 < n) : (changeCut t hn).Available ⊥ := by
  intro u x hx w hw
  change w ∉ (if n = 0 then ∅ else A.spec m (t.φ x))
  rw [ite_eq_right hn.ne']
  exact av hx hw

theorem unit_iff (s : Scale Q.q P) (d : 𝓞 K) : Killed Q s d ↔ UnitTest Q d := by
  constructor
  · intro pass F _ A t nq av w hw bad
    obtain ⟨l,hl⟩ := core s
    let T : TagTest Q s (reset A s.m_pos) Bool := ⟨changeCut t s.m_pos,nq,l,hl⟩
    exact pass T ⟨cut_available av s.m_pos,fun i => Fin.elim0 i⟩ w hw
      (mt (cut_pass t s.m_pos w).mp bad)
  · intro pass F _ A t good w hw bad
    exact pass (changeCut t.toCoreTest zero_lt_one) t.q_ne
      (cut_available good.available zero_lt_one) w hw
      (mt (cut_pass t.toCoreTest zero_lt_one w).mp bad)

#print axioms unit_iff
end Bit
end Orbit23
