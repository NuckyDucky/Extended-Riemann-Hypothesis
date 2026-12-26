import SinglePrice
import RecodePrice
import TurnDepth
import OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Transfer.SpectralAlgebra
/- Price-preserving multiplication even at a determinant divisor.
Uses CoreTest.eval_smul and Pass.smul from OpenAI math (Apache-2.0).
The bound is uniform over the choice of multiplier inside the stated width. -/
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


variable {E ι : Type} [Fintype ι] {n C : ℕ} {Q : DigitPrime K}
    {P : ScaleParams} {s : Scale Q.q P} {V : View Plane E} {lows : ι → Low Q E}
    {y : Fin n → E → 𝓞 K}

theorem preserve (a : Admissible Q s C V lows y)
    (c : Fin n → 𝓞 K) (hc : ∀ j, WidthLE (c j) (√(log s.m))) :
    Admissible Q s (C+1) V lows (fun j => c j • y j) := by
  refine ⟨a.low.mono le_rfl (pow_le_pow_right₀ (by exact_mod_cast s.m_pos) (Nat.le_succ C)),?_,?_⟩
  · intro j e σ
    rw [Pi.smul_apply,smul_eq_mul,map_mul,norm_mul]
    have b := mul_le_mul (hc j σ) (a.height j e σ) (norm_nonneg _) (exp_pos _).le
    rw [← exp_add] at b
    push_cast
    convert b using 2
    ring
  · intro k _ A t good j R h
    rw [CoreTest.eval_smul]
    exact (a.tag t good j R h).smul _

/-- One common witness before the scalar is chosen. Arbitrarily large
fixed targets are allowed, with a single uniform size exponent. -/
theorem flexible (Q : DigitPrime K) (hq : 1000000 ≤ Q.q) (P : ScaleParams)
    (H : ColdPrice K) (J : ColdPrice (ZMod Q.q)) :
    ∃ B : ℕ, ∀ R : ℝ, ∀ᶠ s in Scale.large Q.q P,
    ∃ (L : Type) (_ : Finite L) (_ : Nonempty L) (I : Type) (_ : Fintype I)
      (m : ℕ) (_ : NeZero m) (W : View Plane L) (l : I → Low Q L) (w : Fin m → L → 𝓞 K),
      Admissible Q s B W l w ∧ R ≤ gain H J W l w ∧
      ∀ c : Fin m → 𝓞 K, (∀ j, c j ≠ 0) → (∀ j, WidthLE (c j) (√(log s.m))) →
        Admissible Q s (B+1) W l (fun j => c j • w j) ∧
        gain H J W l (fun j => c j • w j) = gain H J W l w := by
  obtain ⟨B,hb⟩ := raw_supply Q hq P H J
  refine ⟨B,fun R => ?_⟩
  filter_upwards [hb R] with s hs
  obtain ⟨L,a,b,I,f,m,g,W,l,w,ad,price⟩ := hs
  exact ⟨L,a,b,I,f,m,g,W,l,w,ad,price,fun c hn hw =>
    ⟨preserve ad c hw,scalar_same H J W l w c hn⟩⟩

open Plane23.Patch23 in
theorem square_margin {p : ℕ} (hp : p.Prime) (hn : p ≠ 23) (sel : Missing p)
    (Q : DigitPrime K) (hq : 1000000 ≤ Q.q) (P : ScaleParams)
    (H : ColdPrice K) (J : ColdPrice (ZMod Q.q)) :
    ∃ B : ℕ, ∀ R : ℝ, ∀ᶠ s in Scale.large Q.q P,
    ∃ (L : Type) (_ : Finite L) (_ : Nonempty L) (I : Type) (_ : Fintype I)
      (m : ℕ) (_ : NeZero m) (W : View Plane L) (l : I → Low Q L) (w : Fin m → L → 𝓞 K),
      Admissible Q s B W l w ∧ R ≤ gain H J W l w ∧
      ∀ d : ℤ, Common p (X p) (PF.per p) d ↔
        d ∣ (p:ℤ)^2 ∧ ∀ j e, (d : 𝓞 K) ∣ w j e := by
  obtain ⟨B,hb⟩ := flexible Q hq P H J
  have ht : Tendsto (fun s : Scale Q.q P => exp (√(log s.m))) (Scale.large Q.q P) atTop :=
    tendsto_exp_atTop.comp (tendsto_sqrt_atTop.comp (tendsto_log_atTop.comp Scale.tendsto_m_real))
  refine ⟨B+1,fun R => ?_⟩
  filter_upwards [hb R,ht.eventually (eventually_ge_atTop ((p:ℝ)^2))] with s hs bound
  obtain ⟨L,a,b,I,f,m,g,W,l,w,_,price,all⟩ := hs
  obtain ⟨ad,eq⟩ := all (fun _ => (p : 𝓞 K)^2)
    (fun _ => pow_ne_zero 2 (by exact_mod_cast hp.ne_zero)) (by
      intro j σ
      rw [map_pow,map_natCast,norm_pow,Complex.norm_natCast]
      exact bound)
  refine ⟨L,a,b,I,f,m,g,W,l,_,ad,price.trans_eq eq.symm,fun d => ?_⟩
  rw [classified hp hn,ite_eq_left sel]
  refine ⟨fun hd => ⟨hd,fun j e => ?_⟩,And.left⟩
  apply dvd_mul_of_dvd_left
  simpa using map_dvd (Int.castRingHom (𝓞 K)) hd

#print axioms preserve
#print axioms flexible
#print axioms square_margin
end Orbit23
