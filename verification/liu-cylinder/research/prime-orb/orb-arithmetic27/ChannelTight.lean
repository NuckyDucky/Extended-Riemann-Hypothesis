import ChannelSaving
import ChannelBinary

/-! ## An exact decomposition of the gap to the ceiling

Uses the OpenAI math plane and price API, revision
0a7d702ba75db81ba09de7600adeefcd637588c1, Apache-2.0.
-/
noncomputable section
namespace OrbArithmetic.Channel
open Filter Real NumberField FieldTarget MeasureTheory
open OAI.NumberTheory.Transcendence.Tensor OAI.NumberTheory.Transcendence.Arith
open OAI.NumberTheory.ExtendedRiemannHypothesis
open Primes Activation Activation.Extraction
open OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror (reflY reflY_zero reflY_one reflY_symm reflY_reflY reflY_eq)
open scoped Classical RealInnerProductSpace Topology
set_option linter.concreteInstances false
set_option maxRecDepth 5000
set_option maxHeartbeats 950000

variable {K : Type} [Field K] [NumberField K] {Q : DigitPrime K} {sa : ScaleParams}
  {s : Scale Q.q sa} {E ι X : Type} {n C : ℕ} {V : View Plane E}
  {a : ι → Low Q E} {y : Fin n → E → 𝓞 K}

variable {F κ : Type} {W : View Plane F} {b : κ → Low Q F} {z : Fin n → F → 𝓞 K}
open Activation.LowSensors
variable {A : Type} [Field A] {H : ColdPrice A} {i : K →+* A} {J : ColdPrice (ZMod Q.q)}
  [Finite E] [Nonempty E] [Fintype ι] {M B : ℝ}

variable {slots : ℕ} {l : ℝ}

/-- The reduction loss, the loss due to unused residues, the remaining
low loss and the final-site loss are separately nonnegative. -/
def drop (G : ColdPrice K) (J : ColdPrice (ZMod Q.q)) (V : View Plane E) :=
  G.center V - J.center V

def localLoss (J : ColdPrice (ZMod Q.q)) (V : View Plane E) (a : ι → Low Q E) :=
  J.center V + charge a - saving a - J.center (V.withLows a)

def finalLoss {T : Type} (J : ColdPrice (ZMod Q.q)) (V : View Plane E) (a : ι → Low Q E)
    (z : E → T) (f : T → X) :=
  J.center (V.withLows a) + log (Nat.card (Set.range f))/100 -
    J.center (V.withLows a ⊔ View.copy finalSite (f ∘ z))

variable {T : Type} [Finite T] [Nonempty T] {z : E → T} {f : T → X}

omit [Nonempty E] [Finite T] [Nonempty T] in
theorem deficit [NeZero n] (G : ColdPrice K) (J : ColdPrice (ZMod Q.q)) (V : View Plane E)
    (a : ι → Low Q E) (z : E → T) (f : T → X) :
    n * (price f n - jointGain G J V a n (f ∘ z)) =
      drop G J V + saving a + localLoss J V a + finalLoss J V a z f := by
  unfold drop localLoss finalLoss price jointGain
  have hn : (n:ℝ) ≠ 0 := by exact_mod_cast (NeZero.pos n).ne'
  field_simp
  ring

theorem parts (red : IsReduction (H.global i) Q.res J)
    (held : ∀ j, V.center.HoldsOn (a j).cell (a j).res) (z : E → T) (f : T → X) :
    0 ≤ drop (H.restrict i) J V ∧ 0 ≤ saving a ∧ 0 ≤ localLoss J V a ∧
    0 ≤ finalLoss J V a z f := by
  refine ⟨sub_nonneg.mpr ?_,saving_nonneg a,sub_nonneg.mpr (low_geometry J held),
    sub_nonneg.mpr (copy_bound _ _)⟩
  rw [ColdPrice.restrict_center]
  exact reduction red V

theorem exact_iff [NeZero n] (red : IsReduction (H.global i) Q.res J)
    (held : ∀ j, V.center.HoldsOn (a j).cell (a j).res) (z : E → T) (f : T → X) :
    jointGain (H.restrict i) J V a n (f ∘ z) = price f n ↔
    drop (H.restrict i) J V = 0 ∧ saving a = 0 ∧ localLoss J V a = 0 ∧ finalLoss J V a z f = 0 := by
  have e := deficit (n:=n) (H.restrict i) J V a z f
  obtain ⟨d,p,q,r⟩ := parts red held z f
  constructor
  · intro h
    rw [h,sub_self,mul_zero] at e
    exact ⟨by linarith,by linarith,by linarith,by linarith⟩
  · rintro ⟨h₁,h₂,h₃,h₄⟩
    rw [h₁,h₂,h₃,h₄,add_zero,add_zero,add_zero] at e
    exact (sub_eq_zero.mp ((mul_eq_zero.mp e).resolve_left
      (by exact_mod_cast (NeZero.pos n).ne'))).symm

theorem improved_ceiling [NeZero n] (red : IsReduction (H.global i) Q.res J)
    (held : ∀ j, V.center.HoldsOn (a j).cell (a j).res) (z : E → T) (f : T → X) :
    jointGain (H.restrict i) J V a n (f ∘ z) +
      (drop (H.restrict i) J V + saving a + localLoss J V a) / n ≤ price f n := by
  have e := deficit (n:=n) (H.restrict i) J V a z f
  have h := (parts red held z f).2.2.2
  rw [add_comm,← le_sub_iff_add_le,div_le_iff₀ (by exact_mod_cast NeZero.pos n)]
  linear_combination h - e

open OrbArithmetic.Radix (tuple)
open OrbArithmetic.Cylinders (Words)
open OrbArithmetic.Thin (fixed)

theorem Universal.loss [NeZero n] {k bits : ℕ}
    (h : Universal Q s (H.restrict i) J C slots l V a y) (red : IsReduction (H.global i) Q.res J)
    (hk : k ≤ slots) (cap : 2^bits ≤ Q.q^k) (f : Words bits n → X) :
    let z : E → Words bits n := tuple (fixed bits 0 le_rfl) k Q s.m y
    drop (H.restrict i) J V + saving a + localLoss J V a + finalLoss J V a z f ≤ n * l := by
  let z : E → Words bits n := tuple (fixed bits 0 le_rfl) k Q s.m y
  have le := (h.range red hk cap f).1
  change price f n - l ≤ jointGain (H.restrict i) J V a n (f ∘ z) at le
  refine (deficit (n:=n) (H.restrict i) J V a z f).symm.trans_le ?_
  exact mul_le_mul_of_nonneg_left (by linarith only [le]) (by positivity)

#print axioms deficit
#print axioms parts
#print axioms exact_iff
#print axioms improved_ceiling
#print axioms Universal.loss
end OrbArithmetic.Channel
