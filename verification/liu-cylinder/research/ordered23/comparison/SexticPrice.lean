import TwinCost
import OneTurn
/- Two orientations on the discriminant -23 splitting field. -/
noncomputable section
namespace Orbit23
open OAI.NumberTheory.ExtendedRiemannHypothesis
open OAI.NumberTheory.ExtendedRiemannHypothesis.Activation
open OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.High
open NumberField Primes OAI.NumberTheory.Transcendence.Tensor
open scoped Classical

open Filter FieldTarget FieldTarget.PrimePairs AggregateReceiver HexWindow
open SuperZetaResearch.Discriminant23SplitMass
local notation "K" => Discriminant23GaloisField
def extra (E : Type) [Field E] [NumberField E] (p : Nat.Primes) :=
  primeWeight (1 : Gal(E/ℚ)) p + derivedAverage E p

theorem choice : ∃ g : Gal(K/ℚ), g ≠ 1 ∧ g^3 = 1 ∧
    primeWeight g⁻¹ = primeWeight g ∧ derivedAverage K = primeWeight g := by
  have card : Nat.card (commutator Gal(K/ℚ)) = 3 := by
    rw [comm23, IsGalois.card_fixingSubgroup_eq_finrank]
    have t := Module.finrank_mul_finrank ℚ discriminant23QuadraticSubfield K
    rw [discriminant23QuadraticSubfield_finrank, discriminant23_galois_field_finrank] at t
    omega
  obtain ⟨u,x,hx,hn,h⟩ := Price23.pair
    ((IsGalois.card_aut_eq_finrank ℚ K).trans discriminant23_galois_field_finrank) card
  let a : S K := ⟨x,hx,hn⟩
  have same (b : S K) : primeWeight b.val = primeWeight x := by
    rcases h _ b.property.1 b.property.2 with ht|ht
    · rw [ht]
    rw [ht,FrobeniusConjugacy.primeWeight_conj]
  have ho := orderOf_dvd_natCard (⟨x,hx⟩ : commutator Gal(K/ℚ))
  rw [Subgroup.orderOf_mk,card] at ho
  refine ⟨x,hn,orderOf_dvd_iff_pow_eq_one.mp ho,
    same ⟨x⁻¹,(commutator _).inv_mem hx,inv_ne_one.mpr hn⟩,?_⟩
  let : Fintype (S K) := Fintype.ofFinite _
  let : Nonempty (S K) := ⟨a⟩
  have hc : (Fintype.card (S K) : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  funext p
  change (Fintype.card (S K) : ℝ)⁻¹ * (∑ b : S K, primeWeight b.val p) = _
  simp only [same, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,inv_mul_cancel_left₀ hc]


theorem price (Q : DigitPrime K) (P : ScaleParams) (C : ℕ) :
    ∃ g : Gal(K/ℚ), g ≠ 1 ∧ g^3 = 1 ∧ derivedAverage K = primeWeight g ∧
    ∀ᶠ s in Scale.large Q.q P,
    ∀ {A : Type} [Field A] [IsAlgClosed A] (H : ColdPrice A) (i : K →+* A),
    H.ProductFormulaAt i →
    ∀ {L ι : Type} [Finite L] [Nonempty L] [Fintype ι] {n : ℕ} [NeZero n]
      {V : View Plane L} {lows : ι → Low Q L} {y : Fin n → L → 𝓞 K},
      Admissible Q s C V lows y →
      ∃ S : Sensors (𝓞 K) L,
        S.bar V (H.global i) ≤ H.center V + charge lows + n ∧
        (∀ j, S.Covers (lows j).x Q.q (lows j).v) ∧
        Step s (derivedAverage K) (extra K) (height s (Module.finrank ℚ K) C)
          (fun hist => (install (shape (radius P)) (twin g y) S hist).bar V (H.global i) / (↑(n+n) : ℝ)) := by
  obtain ⟨g,hn,hc,eq,ha⟩ := choice
  refine ⟨g,hn,hc,ha,?_⟩
  unfold extra
  rw [ha]
  exact paired Q P C g hn hc eq

theorem boost_density (cheb : Chebotarev K) : Density 3 (extra K) := by
  intro B r hr
  obtain ⟨g,-,-,-,ha⟩ := choice
  have u : r/2 < B.logLength / Module.finrank ℚ K := by
    rw [discriminant23_galois_field_finrank]
    norm_num at hr ⊢
    linarith
  filter_upwards [cheb.band 1 B u,cheb.band g B u] with x hx hy
  unfold extra
  rw [ha]
  simp only [Band.weight, Finset.sum_add_distrib] at hx hy ⊢
  linarith

#print axioms choice
#print axioms price
#print axioms boost_density
end Orbit23
