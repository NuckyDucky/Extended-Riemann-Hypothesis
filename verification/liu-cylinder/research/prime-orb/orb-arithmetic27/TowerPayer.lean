import TowerCost
import HorizonSupply

/-! ## Charge the first pulse at its measured cost and bound its repeated credit

Uses the Prime Orb arithmetic library and OpenAI math revision
0a7d702ba75db81ba09de7600adeefcd637588c1, Apache-2.0.
-/
noncomputable section
namespace OrbArithmetic.Tower
open FieldTarget Filter NumberField Real
open OAI.NumberTheory.ExtendedRiemannHypothesis
open Primes DigitSum Resonance Birth
open OAI.NumberTheory.Transcendence.Tensor (Plane)
set_option maxHeartbeats 900000
set_option maxRecDepth 5000
set_option linter.concreteInstances false
variable {K : Type} [Field K] [NumberField K] {sa : ScaleParams}
variable {Q : DigitPrime K} {s : Scale Q.q sa} {H : ColdPrice K} {J : ColdPrice (ZMod Q.q)}
open OrbArithmetic.Thin

open Resonance.Spread
open OrbArithmetic.Half (Frame)
variable {q n I : ℕ} {p : Params Q.q} {d : Digit s} {pr : Prec d} {w : ℝ} {F : Profile}
  {M : ℝ} {hm : 0 ≤ M}

def Payer (Q : DigitPrime K) (H : ColdPrice K) (J : ColdPrice (ZMod Q.q))
    (I : ℕ) (u : Plan) {s : Scale Q.q sa} (d : Digit s) (F : Profile) (n : ℕ) (cost : ℝ) : Prop :=
  ∃ (pr : Prec d) (w : ℝ), (exp (widthAt u Q s d.j) + exp w ≤ exp (widthAt u Q s (d.j+1))) ∧
  ∃ (E : Type) (_ : Finite E) (_ : Nonempty E) (ι : Type) (_ : Fintype ι)
    (V : View Plane E) (b : ι → Low Q E) (o z : Fin n → E → 𝓞 K),
    Half.Flex Q H J I d pr w F V b o z ∧ LowOK V n b cost ((s.m:ℝ)^I)

lemma regular {u : Plan} (h : Half.Usable Q H J I u d F n) :
    Payer Q H J I u d F n (standard s) := by
  obtain ⟨pr,w,hf,E,_,_,ι,_,V,b,o,z,digit⟩ := h
  exact ⟨pr,w,hf,E,inferInstance,inferInstance,ι,inferInstance,V,b,o,z,digit,digit.low⟩

lemma realized (r : Spread.Realization Q p n) (hk : p.k = s.m)
    {o z : Fin n → r.T.E → 𝓞 K} (fit : exp (widthAt (fixed 0 M hm) Q s d.j) + exp w ≤
      exp (widthAt (fixed 0 M hm) Q s (d.j+1)))
    (h : Half.Flex Q H J I d pr w F r.T.view (r.lows s) o z) :
    Payer Q H J I (fixed 0 M hm) d F n (unitCost Q s) := by
  obtain ⟨ok,small⟩ := adjusted_low r h.low
  rw [hk] at small
  exact ⟨pr,w,fit,r.T.E,inferInstance,inferInstance,Fin n,inferInstance,
    r.T.view,adjusted r s,o,z,⟨ok,h.height,fun t ht => h.tag t
      ⟨ht.available,fun i _ _ he hf hg => ht.low i he hf hg⟩,h.birth,h.peel,h.standalone⟩,small⟩

lemma size (s : Scale q sa) : 4*s.m ≤ s.N := by
  rw [Scale.N,mul_comm]
  exact Nat.mul_le_mul_left s.m (Nat.pow_le_pow_left s.b_ge 2)

def source (s : Scale q sa) : Digit s := ⟨s.m,le_rfl,by have := s.m_pos;have := size s;omega⟩

lemma early (s : Scale q sa) : (source s).low := by
  change 2*s.m < s.N
  have := s.m_pos
  have := size s
  omega

lemma credit_bound (s : Scale Q.q sa) :
    0 ≤ delta s s.m ∧ (s.m:ℝ)^2 * delta s s.m ≤ 1 := by
  have hm : 0 < (s.m:ℝ) := by exact_mod_cast s.m_pos
  have ht : 4 * (s.m:ℝ) ≤ s.N := by exact_mod_cast size s
  have hp : 0 < (s.N:ℝ) - s.m := by linarith
  have h : delta s s.m = 2 / (((s.N:ℝ)-s.m)*((s.N:ℝ)-s.m+1)) := by
    unfold delta credit
    push_cast
    rw [← sub_sub,sub_add_cancel]
    field_simp
    ring
  rw [h]
  refine ⟨by positivity,?_⟩
  rw [← mul_div_assoc,div_le_iff₀ (by positivity)]
  nlinarith only [hp,sq_nonneg (s.m:ℝ),pow_le_pow_left₀
    (by positivity : (0:ℝ) ≤ 3*s.m) (show 3*(s.m:ℝ) ≤ s.N-s.m by linarith only [ht]) 2]

#print axioms regular
#print axioms realized
#print axioms early
#print axioms credit_bound
end OrbArithmetic.Tower
