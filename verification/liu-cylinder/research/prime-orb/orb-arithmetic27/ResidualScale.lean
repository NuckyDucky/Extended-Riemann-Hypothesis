import ResidualRich
import ChannelRange

/-! ## Fixed admissibility exponent on the original scale filter

Uses the OpenAI math plane and price API, revision
0a7d702ba75db81ba09de7600adeefcd637588c1, Apache-2.0.
-/
noncomputable section
namespace OrbArithmetic.Residual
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

open OrbArithmetic.Channel
variable {T Y : Type} {G : ColdPrice K} {J : ColdPrice (ZMod Q.q)}

open OrbArithmetic.Sectors (tops)
open OrbArithmetic.Thin
open OrbArithmetic.Spectrum (room_eventually)

def Example (Q : DigitPrime K) (s : Scale Q.q sa) (G : ColdPrice K)
    (J : ColdPrice (ZMod Q.q)) (C slots n : ℕ) (ρ L : ℝ) : Prop :=
  ∃ (E : Type) (_ : Fintype E) (_ : Nonempty E) (ι : Type) (_ : Fintype ι)
    (V : View Plane E) (a : ι → Low Q E) (y : Fin n → E → 𝓞 K),
    Universal Q s G J C slots L V a y ∧ Rich G J V a n ρ L (tops Q s.m slots y)

theorem examples (Q : DigitPrime K) (hq : 1000000 ≤ Q.q) (sa : ScaleParams)
    (G : ColdPrice K) (J : ColdPrice (ZMod Q.q)) :
    ∃ (C₀ : ℕ) (L : ℝ), ∀ C : ℕ, C₀ ≤ C → ∀ᶠ s in Scale.large Q.q sa, ∀ᶠ n : ℕ in atTop,
    0 < n ∧ ∀ slots : ℕ, overhead Q slots ≤ C * √(log s.m) →
    ∀ (ρ : ℝ), 1 < ρ → Example Q s G J C slots n ρ L := by
  obtain ⟨C₀,L,h⟩ := Channel.labels Q hq sa G J
  refine ⟨C₀,L,fun C hc => ?_⟩
  filter_upwards [h,room_eventually Q sa C] with s hs room
  filter_upwards [hs] with n hn
  refine ⟨hn.1,fun slots fit ρ hρ => ?_⟩
  let S := Fin n → ZMod (Q.q^slots)
  obtain ⟨R,hR,cap⟩ := large S hρ
  obtain ⟨E,_,_,ι,_,V,a,y,z,adm,small,high,onto,price⟩ :=
    hn.2 C hc slots (fit.trans room) fit (S × Fin (R+1)) Prod.fst
  let := Fintype.ofFinite E
  have rich := amplify hn.1 hρ hR cap z onto price
  have eq : tops Q s.m slots y = Prod.fst ∘ z := funext fun e => funext fun i => high i e
  rw [← eq] at rich
  exact ⟨E,inferInstance,inferInstance,ι,inferInstance,V,a,y,
    ⟨adm,small,rich.onto,rich.lower⟩,rich⟩

theorem fixed_examples (Q : DigitPrime K) (hq : 1000000 ≤ Q.q) (sa : ScaleParams)
    (G : ColdPrice K) (J : ColdPrice (ZMod Q.q)) :
    ∃ (I : ℕ) (L : ℝ), ∀ C : ℕ, I ≤ C → ∀ slots : ℕ,
    ∀ᶠ s in Scale.large Q.q sa, ∀ᶠ n : ℕ in atTop, 0 < n ∧
    ∀ (ρ : ℝ), 1 < ρ → Example Q s G J C slots n ρ L := by
  obtain ⟨I,L,h⟩ := examples Q hq sa G J
  refine ⟨I+1,L,fun C hc slots => ?_⟩
  have high : Tendsto (fun s : Scale Q.q sa => (C:ℝ) * √(log s.m)) (Scale.large Q.q sa) atTop :=
    (tendsto_sqrt_atTop.comp (tendsto_log_atTop.comp Scale.tendsto_m_real)).const_mul_atTop
      (by exact_mod_cast (show 0 < C by omega))
  filter_upwards [h C (by omega),high.eventually (eventually_ge_atTop (overhead Q slots))]
    with s hs fit
  filter_upwards [hs] with n hn
  exact ⟨hn.1,hn.2 slots fit⟩

theorem five {q : ℕ} (hq : 1000000 ≤ q) (r : ℕ) : 2^(81*r) ≤ q^(5*r) := by
  rw [pow_mul,pow_mul]
  exact Nat.pow_le_pow_left ((show 2^81 ≤ (1000000:ℕ)^5 by norm_num).trans
    (Nat.pow_le_pow_left hq _)) _

#print axioms examples
#print axioms fixed_examples
#print axioms five
end OrbArithmetic.Residual
