import SingleCost

/-! ## An expensive first 277 sum across the entire scale range

Uses the OpenAI math plane and price API, revision
0a7d702ba75db81ba09de7600adeefcd637588c1, Apache-2.0.
-/
noncomputable section
namespace OrbArithmetic.Horizon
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

open OrbArithmetic.Thin
open OrbArithmetic.Radix (limit limit_eq)
open OrbArithmetic.Sectors (high mirror flipLow)
variable {G : ColdPrice K} {J : ColdPrice (ZMod Q.q)} {slots m : ℕ}
  {l l' : ℝ} {proj : E → X} {next : F → E}
  {B U : View Plane X} {u v : X → Fin n → ZMod (Q.q^slots)}
open OrbArithmetic.Channel
open OrbArithmetic.Cylinders OrbArithmetic.Signed
open OrbArithmetic.Single (Picks)
open OrbArithmetic.Radix (seen tuple)
variable {d k bits : ℕ}

lemma enough (d : ℕ) (T : ℝ) : ∃ b : ℕ, 0 < b ∧ T ≤ firstCost d (3^(d+1)*b) := by
  have pos : 0 < fraction d * (3:ℝ)^(d+1) * log 2 / 100 :=
    div_pos (mul_pos (mul_pos (fraction_pos d) (by positivity))
      (log_pos (by norm_num))) (by norm_num)
  obtain ⟨b,hb⟩ := exists_nat_gt (T/(fraction d * (3:ℝ)^(d+1) * log 2 / 100))
  have le := (div_lt_iff₀ pos).mp (hb.trans_le (Nat.cast_le.mpr (Nat.le_succ b)))
  refine ⟨b+1,by omega,?_⟩
  rw [Channel.split]
  refine le.le.trans (le_trans (le_of_eq ?_) (le_add_of_nonneg_right (rest_bound _ _).1))
  unfold bothCost
  push_cast
  ring

lemma fits (Q : DigitPrime K) (k : ℕ) :
    ∀ᶠ z in Varying.horizon Q.q, overhead Q k ≤ z.2.m * Q.c ∧
      overhead Q k ≤ √(log z.2.m) := by
  filter_upwards [(Varying.tm.atTop_mul_const Q.c_pos).eventually (eventually_ge_atTop (overhead Q k)),
    Varying.tl.eventually (eventually_ge_atTop ((overhead Q k)^2))] with z hm hl
  exact ⟨hm,Real.le_sqrt_of_sq_le hl⟩

def Test (Q : DigitPrime K) (s : Scale Q.q sa) (G : ColdPrice K) (J : ColdPrice (ZMod Q.q))
    (C k bits d n : ℕ) (T : ℝ) : Prop :=
  ∃ (E : Type) (_ : Finite E) (_ : Nonempty E) (ι : Type) (_ : Fintype ι)
    (V : View Plane E) (a : ι → Low Q E) (y : Fin n → E → 𝓞 K),
    Admissible Q s C V a y ∧
    (∀ i e, WidthLE (y i e) (s.m * Q.c + overhead Q k)) ∧
    Function.Surjective (tuple (fixed bits 0 le_rfl) k Q s.m y) ∧
    ∀ (P : Type) [Field P] [IsAlgClosed P] [CharP P 277] (e : Packing d bits) (t : Picks d bits n),
      T ≤ seen Q s.m k bits G J V a y (Single.first P e t)

/-- Threshold and block depth may be chosen after the digit complexity.
No terminal, packing, or realization of characteristic 277 is fixed until after y. -/
theorem test (Q : DigitPrime K) (hq : 1000000 ≤ Q.q)
    (G : ColdPrice K) (J : ColdPrice (ZMod Q.q)) :
    ∃ C : ℕ, ∀ d : ℕ, ∀ T : ℝ, ∃ b : ℕ, 0 < b ∧
      ∀ᶠ z in Varying.horizon Q.q, ∀ᶠ n : ℕ in atTop,
        0 < n ∧ Test Q z.2 G J C (3^(d+1)*b) (3^(d+1)*b) d n T := by
  obtain ⟨C₀,L,h⟩ := Horizon.lower Q hq G J
  refine ⟨C₀+1,fun d T => ?_⟩
  obtain ⟨b,hb,cost⟩ := enough d (T+L)
  let k := 3^(d+1)*b
  refine ⟨b,hb,?_⟩
  filter_upwards [h,fits Q k] with z hs fit
  filter_upwards [hs] with n hn
  have : NeZero n := ⟨hn.1.ne'⟩
  have ok : overhead Q k ≤ (↑(C₀+1:ℕ):ℝ) * √(log z.2.m) :=
    fit.2.trans (le_mul_of_one_le_left (Real.sqrt_nonneg _) (by exact_mod_cast Nat.succ_pos C₀))
  obtain ⟨E,_,_,ι,_,V,a,y,u⟩ := hn.2 (C₀+1) (Nat.le_succ _) k fit.1 ok
  have cap : 2^k ≤ Q.q^k := Nat.pow_le_pow_left Q.q_one_lt _
  obtain ⟨onto,read⟩ := u.read le_rfl cap
  refine ⟨hn.1,E,inferInstance,inferInstance,ι,inferInstance,V,a,y,u.adm,?_,onto,?_⟩
  · simpa only [limit_eq] using u.small
  intro P _ _ _ e t
  have pay := read _ (Single.first P e t)
  rw [Single.first_price] at pay
  exact le_trans (le_sub_iff_add_le.mpr cost) pay

#print axioms enough
#print axioms fits
#print axioms test
end OrbArithmetic.Horizon
