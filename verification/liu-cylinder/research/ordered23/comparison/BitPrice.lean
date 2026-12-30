import Margin
import TurnDepth
import OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.MaskPrice.Kernels
import OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Transfer.SpectralAlgebra
/- A single fresh bit at the final site, normalized by one output.
The price identity uses OpenAI math Activation/MaskPrice/Kernels,
Comparison/Gain and Activation/Transfer/SpectralAlgebra, Apache-2.0. -/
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
variable {Q : DigitPrime K} {P : ScaleParams}

def empty (Q : DigitPrime K) : Fin 0 → Low Q Bool := Fin.elim0
def bit : Bool → 𝓞 K := fun b => if b then 1 else 0
def output (d : 𝓞 K) : Fin 1 → Bool → 𝓞 K := fun _ => d • bit

theorem exact_gain (H : ColdPrice K) (J : ColdPrice (ZMod Q.q)) {d : 𝓞 K} (hd : d ≠ 0) :
    gain H J ⊥ (empty Q) (output d) = log 2 / 100 := by
  have nil : (⊥ : View Plane Bool).withLows (empty Q) = ⊥ := by
    ext u a b
    simp [View.rel_withLows]
  have inj : Function.Injective (fun e j => output d j e) := by
    intro a b h
    have u := congrFun h 0
    cases a <;> cases b <;> simp_all [output,bit,eq_comm]
  rw [gain,View.withFinal,nil,bot_sup_eq,View.copy_injective _ _ inj,
    Price.center_atom,Price.center_bot,finalSite,norm_smul,norm_axis]
  norm_num [charge,Nat.card_eq_fintype_card]
  ring

/-- All bad tag tests must kill the scalar. -/
def Killed (Q : DigitPrime K) (s : Scale Q.q P) (d : 𝓞 K) : Prop :=
  ∀ {k : Type} [Field k] {A : SpectralAlgebra k s.m} (t : TagTest Q s A Bool),
    t.Good ⊥ (empty Q) → ∀ w : Momentum, w.s = 1 →
      ¬ A.Pass s.m (t.eval bit) w → t.red d = 0

theorem exact_test (s : Scale Q.q P) (C : ℕ) (d : 𝓞 K) :
    Admissible Q s C ⊥ (empty Q) (output d) ↔
      WidthLE d (s.m * Q.c + C * √(log s.m)) ∧ Killed Q s d := by
  constructor
  · intro a
    constructor
    · simpa [output,bit] using a.height 0 true
    intro k _ A t good w hw bad
    by_contra nz
    have pass := a.tag t good 0 w hw
    unfold output at pass
    rw [CoreTest.eval_smul,SpectralAlgebra.Pass,A.spec_smul _ nz] at pass
    exact bad pass
  · rintro ⟨h,kill⟩
    refine ⟨?_,?_,?_⟩
    · constructor
      · intro j; exact Fin.elim0 j
      · simp; positivity
      · simp
      · intro j; exact Fin.elim0 j
      · intro j; exact Fin.elim0 j
      · intro j; exact Fin.elim0 j
    · intro j e
      cases e
      · intro σ
        simp [output,bit,(exp_pos _).le]
      · simpa [output,bit] using h
    · intro k _ A t good j w hw
      unfold output
      rw [CoreTest.eval_smul]
      by_cases pass : A.Pass s.m (t.eval bit) w
      · exact pass.smul _
      rw [kill t good w hw pass,zero_smul]
      exact A.pass_zero _ _

theorem witness {s : Scale Q.q P} {C : ℕ} {d : 𝓞 K}
    (hd : d ≠ 0) (width : WidthLE d (s.m * Q.c + C * √(log s.m)))
    (kill : Killed Q s d) {A : Type} [Field A] [IsAlgClosed A] (H : ColdPrice A)
    (i : K →+* A) (pf : H.ProductFormulaAt i) :
    Above Q C s (log 2 / 100) := by
  obtain ⟨J,hJ⟩ := pf.exists_reduction Q.res (ZMod.ringHom_surjective Q.res)
  exact ⟨A,inferInstance,inferInstance,H,i,J,pf,hJ,Bool,inferInstance,inferInstance,
    Fin 0,inferInstance,1,inferInstance,⊥,empty Q,output d,
    (exact_test s C d).mpr ⟨width,kill⟩,(exact_gain _ J hd).ge⟩

theorem radical {s : Scale Q.q P} (d : 𝓞 K) {n : ℕ} (hn : n ≠ 0) :
    Killed Q s (d^n) ↔ Killed Q s d := by
  constructor
  · intro h k _ A t g w hw bad
    have b := h t g w hw bad
    rw [map_pow] at b
    exact (pow_eq_zero_iff hn).mp b
  · intro h k _ A t g w hw bad
    rw [map_pow,h t g w hw bad,zero_pow hn]

theorem prime_test {s : Scale Q.q P} {p : ℕ} (hp : p.Prime) :
    Killed Q s ((p : 𝓞 K)^2) ↔
      ∀ {k : Type} [Field k] {A : SpectralAlgebra k s.m} (t : TagTest Q s A Bool),
        t.Good ⊥ (empty Q) → ∀ w : Momentum, w.s = 1 →
          ¬ A.Pass s.m (t.eval bit) w → ringChar k = p := by
  rw [radical _ (by decide : 2 ≠ 0)]
  have test (k : Type) [Field k] : (p:k) = 0 ↔ ringChar k = p := by
    rw [CharP.cast_eq_zero_iff k (ringChar k)]
    exact ⟨fun h => (hp.eq_one_or_self_of_dvd _ h).resolve_left (by
      intro e
      have h1 : (1:k) = 0 := by
        rw [← Nat.cast_one,CharP.cast_eq_zero_iff k (ringChar k),e]
      exact one_ne_zero h1),
      fun h => h ▸ dvd_refl _⟩
  unfold Killed
  simp only [map_natCast,test]

#print axioms radical
#print axioms prime_test
#print axioms exact_gain
#print axioms exact_test
#print axioms witness
end Bit
end Orbit23
