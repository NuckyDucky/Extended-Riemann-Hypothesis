import ExtractPair
import LowTune
import AxisLayerDensity
import CylinderCeiling
import MultiGrid
import RecoveredView
/- Paired sextic analogue of the coverage step of openai/math
   Activation/Theorem.lean. See UPSTREAM-LICENSE.txt, Apache-2.0. -/
noncomputable section
namespace Orbit23
open OAI.NumberTheory.ExtendedRiemannHypothesis
open OAI.NumberTheory.ExtendedRiemannHypothesis.Activation
open OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.High
open NumberField Primes OAI.NumberTheory.Transcendence.Tensor
open scoped Classical

open Filter Real FieldTarget AggregateReceiver SuperZetaResearch.Discriminant23SplitMass
section
variable {K : Type} [Field K] [NumberField K] [IsGalois ℚ K]
theorem paired_fine (Q : DigitPrime K) (P : ScaleParams) (C : ℕ)
    (g : Gal(K/ℚ)) (hn : g ≠ 1) (hc : g^3 = 1)
    (eq : primeWeight g⁻¹ = primeWeight g) :
    ∀ᶠ s in Scale.large Q.q P,
    ∀ {A : Type} [Field A] [IsAlgClosed A] (H : ColdPrice A) (i : K →+* A),
    H.ProductFormulaAt i →
    ∀ {L ι : Type} [Finite L] [Nonempty L] [Fintype ι] {n : ℕ} [NeZero n]
      {V : View Plane L} {lows : ι → Low Q L} {y : Fin n → L → 𝓞 K},
      Admissible Q s C V lows y →
      ∃ S : Sensors (𝓞 K) L,
        S.bar V (H.global i) ≤ H.center V + charge lows + (n:ℝ) / s.b ∧
        (∀ j, S.Covers (lows j).x Q.q (lows j).v) ∧
        Step s (primeWeight g) (both g) (height s (Module.finrank ℚ K) C)
          (fun hist => (install (shape (radius P)) (twin g y) S hist).bar V (H.global i) / (↑(n+n) : ℝ)) := by
  have := Mask.law
  have := LocalData.envelope
  have := Sensors.law
  have := Gain.law
  filter_upwards [low_tuned Transfer.transfer Q P C] with s hs
  intro A _ _ H i pf L ι _ _ _ n _ V lows y adm
  obtain ⟨S,old,ch,cov,cert⟩ := hs (H.global i) adm
  change _ ≤ H.center V + _ + _ at old
  refine ⟨S,old,cov,?_⟩
  have hh : 0 ≤ height s (Module.finrank ℚ K) C := by
    change 0 ≤ s.m * Q.c + C * √(log s.m)
    have := Q.c_pos
    positivity
  have hz (j : Fin (n+n)) (l : L) :
      WidthLE (twin g y j l) (height s (Module.finrank ℚ K) C) := by
    unfold twin
    cases finSumFinEquiv.symm j with
    | inl a => exact (adm.height a l).map (MulSemiringAction.toRingHom _ _ g)
    | inr a => exact (adm.height a l).map (MulSemiringAction.toRingHom _ _ g⁻¹)
  have ch' : S.Charged V (H.global i) (↑(n+n) * budget s) := by
    obtain ⟨a,b,d,u,v,w,r,f⟩ := ch
    refine ⟨a,b,d,u,v,w,r,fun T z hz0 => (f T z hz0).trans ?_⟩
    apply mul_le_mul_of_nonneg_left _ hz0
    refine sub_le_sub ?_ le_rfl
    unfold budget
    rw [Nat.cast_add]
    exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (by positivity)) (by positivity)
  exact Orbit23.step pf hh hz ch' (lanes g hn hc eq y cert)


end

local notation "K" => Discriminant23GaloisField

theorem fine (Q : DigitPrime K) (P : ScaleParams) (C : ℕ) :
    ∃ g : Gal(K/ℚ), g ≠ 1 ∧ g^3 = 1 ∧ derivedAverage K = primeWeight g ∧
    ∀ᶠ s in Scale.large Q.q P,
    BandExcess s.b s.m Q.q s.H s.core 6 (derivedAverage K) →
    Within Q s C g (1 / (s.b:ℝ) + startup s + remainder s - 1) := by
  obtain ⟨g,hn,hc,eq,ha⟩ := choice
  have ready := paired_fine Q P C g hn hc eq
  refine ⟨g,hn,hc,ha,?_⟩
  filter_upwards [ready,ready_pool (q := Q.q) (P := P) C] with s hs plan
  intro ex A _ _ H i pf L ι _ _ _ n _ V lows y adm
  obtain ⟨S,old,cov,go⟩ := hs H i pf adm
  have be : both g = extra K := by unfold extra; rw [ha]; rfl
  rw [discriminant23_galois_field_finrank,← ha,be] at go
  have np : 0 < (n:ℝ) := by exact_mod_cast NeZero.pos n
  have scale {a b d : ℝ} (h : 2*(a / (↑(n+n) : ℝ)) ≤ 2*(b / (↑(n+n) : ℝ)) + d) :
      a ≤ b + n*d := by
    rw [Nat.cast_add,← two_mul (n:ℝ),← mul_div_assoc,← mul_div_assoc,
      mul_div_mul_left _ _ two_ne_zero,mul_div_mul_left _ _ two_ne_zero,
      div_le_iff₀ np,add_mul,div_mul_cancel₀ _ np.ne'] at h
    linarith only [h]
  obtain ⟨base,initial,more⟩ := plan _ _ rates.1 rates.2 ex go
  intro E he hl cap
  obtain ⟨t,_,done,pay⟩ := many s more E he
  refine ⟨install (shape (radius P)) (twin g y) S t,?_,?_,same_final V lows g y,?_⟩
  · exact fun a => (cov a).mono (fun _ _ => install_has_old _ _ _)
  · exact fun e h j => (done e h).install_covers _ (twin g y) (shape_small _) (fun _ _ => shape_high_core) S j
  · have start := scale initial
    have fin := scale pay
    have disc := mul_le_mul_of_nonneg_left (total s E he hl cap) (Nat.cast_nonneg n)
    simp only [install] at start fin ⊢
    simp only [div_eq_mul_inv] at old start fin disc ⊢
    linarith only [old,start,fin,disc]


/-- The original normalized gain has arbitrarily small eventual upper bounds,
    uniformly even over prices chosen after the scale. -/
theorem vanishing_upper (Q : DigitPrime K) (P : ScaleParams) (C : ℕ) {ε : ℝ} (ep : 0 < ε) :
    ∀ᶠ s in Scale.large Q.q P, BandExcess s.b s.m Q.q s.H s.core 6 (derivedAverage K) →
    ∀ {A : Type} [Field A] [IsAlgClosed A]
    (H : ColdPrice A) (i : K →+* A), H.ProductFormulaAt i →
    ∀ (J : ColdPrice (ZMod Q.q)), Extraction.IsReduction (H.global i) Q.res J →
      ∀ {L ι : Type} [Finite L] [Nonempty L] [Fintype ι] {n : ℕ} [NeZero n]
      {V : View Plane L} {lows : ι → Low Q L} {y : Fin n → L → 𝓞 K},
        Admissible Q s C V lows y → gain (H.restrict i) J V lows y ≤ ε := by
  obtain ⟨g,_,_,_,cover⟩ := fine Q P C
  have lim : Tendsto (fun s : Scale Q.q P => 1/(s.b:ℝ) + (startup s + remainder s))
      (Scale.large Q.q P) (nhds 0) := by
    simpa only [zero_add] using
      (((tendsto_const_nhds (x := (1:ℝ))).div_atTop Scale.tendsto_b_real).add
        (tiny (q := Q.q) (P := P)))
  filter_upwards [cover,extract_all Q P C (half_pos ep),
    lim.eventually (gt_mem_nhds (half_pos ep))] with s hs read small
  intro ex A _ _ H i pf J red L ι _ _ _ n _ V lows y adm
  exact (read g _ (hs ex) H i pf J red adm).trans (by linarith only [small])

#print axioms paired_fine
#print axioms fine
#print axioms vanishing_upper
end Orbit23
