import BitCut
import WidthLimit
import ReserveLimit
import RootedComparison
/- The alternative scales are from FieldTarget.AxisCofinal.revisit.
Only the tag reindexing below uses the empty low hypothesis.
OpenAI math Comparison/TagTest and Activation/Transfer/Defs, Apache-2.0. -/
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

variable {Q : DigitPrime K} {P P' : ScaleParams} {s : Scale Q.q P} {C : ℕ}
    {L ι : Type} [Fintype ι] [IsEmpty ι] {n : ℕ}
    {V : View Plane L} {lows : ι → Low Q L} {y : Fin n → L → 𝓞 K}

theorem relocate (adm : Admissible Q s C V lows y) (u : Scale Q.q P')
    (big : (s.m:ℝ)*Q.c + C*√(log s.m) ≤ (u.m:ℝ)*Q.c) :
    Admissible Q u 0 V lows y := by
  refine ⟨?_,fun j e => (adm.height j e).mono (by simpa using big),?_⟩
  · constructor
    · intro i; exact isEmptyElim i
    · rw [Finset.sum_eq_zero (fun j _ => isEmptyElim j)]
      positivity
    · simp
    · intro i; exact isEmptyElim i
    · intro i; exact isEmptyElim i
    · intro i; exact isEmptyElim i
  · intro k _ A t good j w hw
    obtain ⟨l,hl⟩ := Bit.core s
    let T : TagTest Q s (Bit.reset A s.m_pos) L :=
      ⟨⟨t.red,t.φ⟩,t.q_ne,l,hl⟩
    have ok : T.Good V lows := by
      refine ⟨?_,fun i => isEmptyElim i⟩
      intro a x hx z hz
      change z ∉ (if s.m = 0 then ∅ else A.spec u.m (t.φ x))
      rw [ite_eq_right s.m_pos.ne']
      exact good.available hx hz
    have pass := adm.tag T ok j w hw
    change w ∉ (if s.m = 0 then ∅ else A.spec u.m (t.eval (y j))) at pass
    rw [ite_eq_right s.m_pos.ne'] at pass
    exact pass

/-- At every single regular scale, without asymptotic restrictions on
the original data, empty low families have nonpositive gain. -/
theorem no_low [Finite L] [Nonempty L] [NeZero n]
    {A : Type} [Field A] [IsAlgClosed A] (H : ColdPrice A) (i : K →+* A)
    (pf : H.ProductFormulaAt i) (J : ColdPrice (ZMod Q.q))
    (red : Extraction.IsReduction (H.global i) Q.res J)
    (adm : Admissible Q s C V lows y) : gain (H.restrict i) J V lows y ≤ 0 := by
  by_contra! profit
  let ε := gain (H.restrict i) J V lows y / 10
  have ep : 0 < ε := by unfold ε; positivity
  let h := (s.m:ℝ)*Q.c + C*√(log s.m)
  have hh : 0 ≤ h := by have := Q.c_pos; unfold h; positivity
  obtain ⟨R,again⟩ := AxisCofinal.revisit Q.q_one_lt s
  have lp : 0 < log Q.q / 6 :=
    div_pos (log_pos (by exact_mod_cast Q.q_one_lt)) (by norm_num)
  have late : ∀ᶠ u in Scale.large Q.q R,
      h ≤ (u.m:ℝ)*Q.c ∧ h + reserve R ε u.m ≤ u.m*(log Q.q/6) := by
    filter_upwards [(Scale.tendsto_m_real.atTop_mul_const Q.c_pos).eventually
      (eventually_ge_atTop h),Scale.tendsto_m.eventually (reserve_small R ep lp h)]
      with u a b
    exact ⟨a,by rwa [mul_comm (u.m:ℝ)]⟩
  have all := AxisCofinal.fibres Q.q_one_lt (late.and (width_limit Q R 0 ep))
  obtain ⟨k,⟨u,hu,_⟩,ok⟩ := (again.and all).exists
  obtain ⟨⟨big,slack⟩,limit⟩ := ok u hu
  have bad := limit H i pf J red (relocate adm u big) h hh adm.height slack
  unfold ε at bad
  linarith

#print axioms relocate
#print axioms no_low
end Orbit23
