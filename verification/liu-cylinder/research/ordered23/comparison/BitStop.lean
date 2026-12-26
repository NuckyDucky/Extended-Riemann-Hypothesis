import NoLow
import SinglePrice
import RecodePrice
import OAI.NumberTheory.ExtendedRiemannHypothesis.Label.Convexity
/- Removing lows by giving the integral signals to the initial view.
Uses OpenAI math Label/Convexity, Comparison/CoreTest and LowSignal (Apache-2.0). -/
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

variable {Q : DigitPrime K} {P : ScaleParams} {s : Scale Q.q P} {C : ℕ}

theorem bit_stop (hp : OnePrice) (s : Scale Q.q P) (C : ℕ)
    {d : 𝓞 K} (hd : d ≠ 0) : ¬ Admissible Q s C ⊥ (Bit.empty Q) (Bit.output d) := by
  obtain ⟨A,a,b,H,i,hf⟩ := hp
  obtain ⟨J,red⟩ := hf.exists_reduction Q.res (ZMod.ringHom_surjective Q.res)
  intro adm
  have h := no_low H i hf J red adm
  rw [Bit.exact_gain _ J hd] at h
  exact (by positivity : 0 < log 2 / 100).not_ge h

variable {L ι : Type} [Finite L] [Nonempty L] [Fintype ι] {n : ℕ} [NeZero n]
    {V W : View Plane L} {lows : ι → Low Q L} {y : Fin n → L → 𝓞 K}
    {A : Type} [Field A] [IsAlgClosed A] (H : ColdPrice A) (i : K →+* A)
    (pf : H.ProductFormulaAt i) (J : ColdPrice (ZMod Q.q))
    (red : Extraction.IsReduction (H.global i) Q.res J)
include pf red

theorem low_cost (adm : Admissible Q s C V lows y) (hv : V ≤ W)
    (known : ∀ j, W.center.Holds (lows j).dest (lows j).x) :
    n * gain (H.restrict i) J V lows y + charge lows ≤
      (H.restrict i).center W - (H.restrict i).center V := by
  let nil : Fin 0 → Low Q L := Fin.elim0
  have new : Admissible Q s C W nil y := by
    refine ⟨?_,adm.height,?_⟩
    · constructor
      · intro j; exact isEmptyElim j
      · rw [Finset.sum_eq_zero (fun j _ => isEmptyElim j)]
        positivity
      · simp; positivity
      · intro j; exact isEmptyElim j
      · intro j; exact isEmptyElim j
      · intro j; exact isEmptyElim j
    · intro k _ B t good j w hw
      apply adm.tag t _ j w hw
      refine ⟨good.available.mono (hv.trans W.le_center),?_⟩
      intro a u f _ _ gap
      exact (good.available.pass (known a) gap).of_last 1
  let F := View.copy finalSite (fun e j => y j e)
  have eq : J.center (W.withFinal lows y) = J.center (W ⊔ F) := by
    have h : ∀ j, (W ⊔ F).center.HoldsOn (↑({(lows j).dest} : Finset Plane)) (lows j).res := by
      intro j u hu
      simp only [Finset.mem_coe,Finset.mem_singleton] at hu
      subst u
      exact ((known j).map Q.res).mono (View.center_mono le_sup_left)
    have z := J.center_sup_join_copies (fun j => {(lows j).dest}) (fun j => (lows j).res) h
    simp only [View.copies_singleton] at z
    change J.center (W.withLows lows ⊔ F) = _
    rw [View.withLows_sup]
    exact z
  have mono := J.center_mono (show V.withFinal lows y ≤ W.withFinal lows y from
    sup_le_sup (View.withLows_mono _ hv) le_rfl)
  rw [eq] at mono
  have zero := no_low H i pf J red new
  have none : W.withLows nil = W := by ext u a b; simp [View.rel_withLows]
  rw [gain,View.withFinal,none,div_le_iff₀ (by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne n) : (0:ℝ) < n),zero_mul] at zero
  have empty : charge nil = 0 := Finset.sum_eq_zero (fun j _ => isEmptyElim j)
  rw [empty] at zero
  change J.center (W ⊔ F) - _ - 0 ≤ 0 at zero
  rw [gain,mul_div_cancel₀ _ (by exact_mod_cast NeZero.ne n : (n:ℝ) ≠ 0)]
  linarith

theorem fresh_low (adm : Admissible Q s C V lows y)
    (profit : 0 < gain (H.restrict i) J V lows y) :
    ∃ j, ¬ V.center.Holds (lows j).dest (lows j).x := by
  by_contra! old
  have bound := low_cost H i pf J red adm le_rfl old
  have ch : 0 ≤ charge lows := Finset.sum_nonneg fun j _ => (lows j).charge_nonneg
  rw [sub_self] at bound
  exact (add_pos_of_pos_of_nonneg (mul_pos (by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne n) : (0:ℝ) < n) profit) ch).not_ge bound

#print axioms bit_stop
#print axioms low_cost
#print axioms fresh_low
end Orbit23
