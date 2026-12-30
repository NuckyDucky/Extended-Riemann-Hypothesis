import ReverseBudget
import Margin
import OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.High.Bridge
/- Adapted from our Fine.lean and ExtractPair.lean. Uses OpenAI math
   Activation/High/Bridge and Activation/Theorem, Apache-2.0.
   Identity only, no prime excess, no assumption on three-cycle weights. -/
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

open private height_range reduction from CylinderCeiling

theorem base_rate : Density 6 (primeWeight (1 : Gal(K/ℚ))) := by
  obtain ⟨_,hi⟩ := AxisLayer.identity K
  rw [discriminant23_galois_field_finrank] at hi
  exact fun B _ h => OrbitFrob.band_lower (by decide) hi B h

set_option maxHeartbeats 1200000 in
theorem width_limit (Q : DigitPrime K) (P : ScaleParams) (C : ℕ) {ε : ℝ} (ep : 0 < ε) :
    ∀ᶠ s in Scale.large Q.q P,
    ∀ {A : Type} [Field A] [IsAlgClosed A] (H : ColdPrice A) (i : K →+* A),
    H.ProductFormulaAt i → ∀ (J : ColdPrice (ZMod Q.q)), Extraction.IsReduction (H.global i) Q.res J →
    ∀ {L ι : Type} [Finite L] [Nonempty L] [Fintype ι] {n : ℕ} [NeZero n]
      {V : View Plane L} {lows : ι → Low Q L} {y : Fin n → L → 𝓞 K},
      Admissible Q s C V lows y →
      ∀ h : ℝ, 0 ≤ h → (∀ j e, WidthLE (y j e) h) →
      h + reserve P ε s.m ≤ s.m * (log Q.q / 6) →
      gain (H.restrict i) J V lows y ≤ 5*ε := by
  have := Mask.law
  have := LocalData.envelope
  have := Sensors.law
  have := Gain.law
  have := Extraction.law
  have ext := Extraction.Law.extract K (Q.c + C) (bound (radius P)) ε
    (add_nonneg Q.c_pos.le (Nat.cast_nonneg _)) (bound_pos _).le ep
  have tiny : Tendsto (fun s : Scale Q.q P => 1/(s.b:ℝ)) (Scale.large Q.q P) (nhds 0) :=
    (tendsto_const_nhds (x := (1:ℝ))).div_atTop Scale.tendsto_b_real
  filter_upwards [Scale.tendsto_m_real.eventually (AxisLayer.auxPrime K),
    Scale.tendsto_m.eventually ext, low_tuned Transfer.transfer Q P C,
    reverse_schedule ep,tiny.eventually (ge_mem_nhds ep)] with s aux read low plan sm
  intro A _ _ H i pf J red L ι _ _ _ n _ V lows y adm h hh hz slack
  obtain ⟨p,hp,hp',split⟩ := aux
  have : Fact p.val.Prime := ⟨p.property⟩
  obtain ⟨ρ⟩ := split.exists_map
  obtain ⟨J',hJ'⟩ := reduction pf ρ
  obtain ⟨S,old,ch,cov,cert⟩ := low (H.global i) adm
  change _ ≤ H.center V + _ + _ at old
  have one (j : Fin n) : (1 : Gal(K/ℚ)) • y j = y j := by
    funext e
    rfl
  have elig (j : Fin n) : Eligible s (1 : Gal(K/ℚ)) V S (y j) := by
    simpa only [inv_one,one] using cert 1 j
  have st := Orbit23.step (s := s) (z := y) (wa := primeWeight (1 : Gal(K/ℚ)))
    (wb := primeWeight (1 : Gal(K/ℚ))) pf hh hz ch (fun j =>
      ⟨1,{1},rfl,by funext p; simp [pooled],by
        intro u hu
        rw [Finset.mem_singleton] at hu
        exact ⟨j,hu ▸ one j⟩,elig j⟩)
  obtain ⟨t,done,pay⟩ := plan _ _ base_rate base_rate st slack
    (by exact_mod_cast p.property.one_lt : 1 < (p.val:ℝ)) hp'
  let T := install (shape (radius P)) y S t
  have np : 0 < (n:ℝ) := by exact_mod_cast NeZero.pos n
  change T.bar V (H.global i) / n ≤ S.bar V (H.global i) / n + 3*ε at pay
  rw [div_le_iff₀ np,add_mul,div_mul_cancel₀ _ np.ne'] at pay
  have hw := (height_range (Q := Q) s C).2
  have recov := read H i Q J red p.val ρ J' hJ' hp V lows y T
    (fun a => (cov a).mono (fun _ _ => install_has_old _ _ _))
    (done.install_covers _ y (shape_small _) (fun _ _ => shape_high_core) S)
    (fun j e => (adm.height j e).mono hw)
  have lowfee := mul_le_mul_of_nonneg_left sm np.le
  rw [← mul_div_assoc,mul_one] at lowfee
  rw [gain,H.restrict_center,div_le_iff₀ np]
  linarith only [recov,pay,old,lowfee]

#print axioms width_limit
end Orbit23
