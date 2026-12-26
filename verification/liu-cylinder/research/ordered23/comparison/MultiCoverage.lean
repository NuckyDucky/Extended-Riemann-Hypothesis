import Coverage
import MultiGrid
import RecoveredView
/- Paired sextic analogue of the coverage step of openai/math
   Activation/High/Bridge.lean. See UPSTREAM-LICENSE.txt, Apache-2.0. -/
noncomputable section
namespace Orbit23
open OAI.NumberTheory.ExtendedRiemannHypothesis
open OAI.NumberTheory.ExtendedRiemannHypothesis.Activation
open OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.High
open NumberField Primes OAI.NumberTheory.Transcendence.Tensor
open scoped Classical

open Filter Real FieldTarget AggregateReceiver SuperZetaResearch.Discriminant23SplitMass
local notation "K" => Discriminant23GaloisField
theorem multi_coverage (cheb : Chebotarev K) (Q : DigitPrime K) (P : ScaleParams) (C : ℕ) :
    ∃ g : Gal(K/ℚ), g ≠ 1 ∧ g^3 = 1 ∧ derivedAverage K = primeWeight g ∧
    ∀ᶠ s in Scale.large Q.q P,
    BandExcess s.b s.m Q.q s.H s.core 6 (derivedAverage K) →
    ∀ {A : Type} [Field A] [IsAlgClosed A] (H : ColdPrice A) (i : K →+* A),
    H.ProductFormulaAt i →
    ∀ {L ι : Type} [Finite L] [Nonempty L] [Fintype ι] {n : ℕ} [NeZero n]
      {V : View Plane L} {lows : ι → Low Q L} {y : Fin n → L → 𝓞 K},
      Admissible Q s C V lows y →
      ∃ B : Sensors (𝓞 K) L,
        B.bar V (H.global i) ≤ H.center V + charge lows + n * (1 + startup s) ∧
        ∀ E : Finset ℕ, (∀ e ∈ E, 1 < e) → ∃ T : Sensors (𝓞 K) L,
        (∀ j, T.Covers (lows j).x Q.q (lows j).v) ∧
        (∀ e ∈ E, ∀ j, T.CoversSmall (twin g y j) e (1 / 100) (bound (radius P))) ∧
        V.withFinal lows (twin g y) = V.withFinal lows y ∧
        T.bar V (H.global i) ≤ B.bar V (H.global i) + n * (∑ e ∈ E, late s e) := by
  obtain ⟨g,hn,hc,ha,ready⟩ := price Q P C
  refine ⟨g,hn,hc,ha,?_⟩
  have dense : Density 6 (derivedAverage K) := by
    rw [ha,← discriminant23_galois_field_finrank]
    exact fun B _ h => cheb.band g B h
  filter_upwards [ready,ready_pool (q := Q.q) (P := P) C] with s hs plan
  intro ex A _ _ H i pf L ι _ _ _ n _ V lows y adm
  obtain ⟨S,old,cov,go⟩ := hs H i pf adm
  rw [discriminant23_galois_field_finrank] at go
  have np : 0 < (n:ℝ) := by exact_mod_cast NeZero.pos n
  have scale {a b d : ℝ} (h : 2*(a / (↑(n+n) : ℝ)) ≤ 2*(b / (↑(n+n) : ℝ)) + d) :
      a ≤ b + n*d := by
    rw [Nat.cast_add,← two_mul (n:ℝ),← mul_div_assoc,← mul_div_assoc,
      mul_div_mul_left _ _ two_ne_zero,mul_div_mul_left _ _ two_ne_zero,
      div_le_iff₀ np,add_mul,div_mul_cancel₀ _ np.ne'] at h
    linarith only [h]
  obtain ⟨base,initial,more⟩ := plan _ _ dense (boost_density cheb) ex go
  refine ⟨install (shape (radius P)) (twin g y) S base,?_,?_⟩
  · have init := scale initial
    simp only [install] at init ⊢
    linarith only [init,old]
  intro E he
  obtain ⟨t,_,done,pay⟩ := many s more E he
  refine ⟨install (shape (radius P)) (twin g y) S t,?_,?_,same_final V lows g y,?_⟩
  · exact fun a => (cov a).mono (fun _ _ => install_has_old _ _ _)
  · exact fun e h j => (done e h).install_covers _ (twin g y) (shape_small _) (fun _ _ => shape_high_core) S j
  · exact scale pay

#print axioms multi_coverage
end Orbit23
