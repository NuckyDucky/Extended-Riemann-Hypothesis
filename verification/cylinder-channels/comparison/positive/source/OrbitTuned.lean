import OrbitAt52

/-!
# Exact range of the explicit price test

The budget is the guaranteed gain per lane after the carry charge.
Vary the regularity of the auxiliary band, keeping the physical center
fixed. The strict lower endpoint is for this price test. No converse
for a prime inequality without the price requirement is asserted.
-/
namespace FieldTarget.OrbitTuned
open NumberField Filter Real MinimalCompositum PrimePairs
open OAI.NumberTheory.ExtendedRiemannHypothesis
open Primes CylinderDet DeterminantBudget
open OrbitRescale (exponent)
open OrbitCostExample (scalar)

noncomputable section

def edge (E : ℕ) : ℝ := max 1 (√((E:ℝ)/2))

def factor (d : ℕ) : ℝ := 1 + (d:ℝ) * (1 + log 3)

def lower (d E : ℕ) : ℝ := 2 + (64 * edge E + 1/50) * factor d

theorem factor_pos (d : ℕ) : 0 < factor d := by
  unfold factor
  have : 0 < log 3 := Real.log_pos (by norm_num)
  positivity

/-- The inverse of the band parameter ranges over an open half line. -/
theorem inverse {c : ℝ} (hc : 0 < c) (E : ℕ) :
    c < 1 ∧ c^2 * (E:ℝ) < 2 ↔ edge E < 1/c := by
  rw [edge,max_lt_iff,Real.sqrt_lt' (by positivity : 0 < 1/c),div_pow,one_pow,
    lt_div_iff₀ hc,lt_div_iff₀ (pow_pos hc 2)]
  constructor
  · rintro ⟨h₁,h₂⟩
    exact ⟨by linarith only [h₁],by linarith only [h₂]⟩
  · rintro ⟨h₁,h₂⟩
    exact ⟨by linarith only [h₁],by linarith only [h₂]⟩

theorem expression {c : ℝ} (hc : c < 1) (d : ℕ) :
    scalar d c = 2 + (64 * (1/c) + 1/50) * factor d := by
  rw [scalar, min_eq_right hc.le, factor]
  ring

theorem choose_iff (d E : ℕ) (G : ℝ) :
    (∃ c : ℝ, 0 < c ∧ c < 1 ∧ c^2 * (E:ℝ) < 2 ∧ scalar d c < G) ↔
      lower d E < G := by
  have hp := factor_pos d
  constructor
  · rintro ⟨c,hc,h₁,h₂,hg⟩
    have hx := (inverse hc E).mp ⟨h₁,h₂⟩
    rw [expression h₁] at hg
    unfold lower
    linarith only [hg, mul_lt_mul_of_pos_right hx hp]
  · intro hg
    unfold lower at hg
    have he : edge E < ((G-2)/factor d - 1/50)/64 := by
      rw [lt_div_iff₀ (by norm_num : (0:ℝ) < 64),lt_sub_iff_add_lt,lt_div_iff₀ hp]
      linarith only [hg]
    obtain ⟨x,hx,hg'⟩ := exists_between he
    have hx0 : 0 < x := lt_trans (by unfold edge; exact lt_of_lt_of_le zero_lt_one (le_max_left ..)) hx
    have hc : 0 < 1/x := by positivity
    obtain ⟨h₁,h₂⟩ := (inverse hc E).mpr (by simpa using hx)
    refine ⟨_,hc,h₁,h₂,?_⟩
    rw [expression h₁,one_div_one_div]
    rw [lt_div_iff₀ (by norm_num : (0:ℝ)<64),lt_sub_iff_add_lt,lt_div_iff₀ hp] at hg'
    linarith only [hg']

/-- Common inhabited band and a strict signed matrix pass in each
direction. A winning dilation may depend on the direction. -/
def Passes (K : Type) [Field K] [NumberField K] (q A J : ℕ) (G : ℝ) : Prop :=
  ∃ P : ScaleParams, P.J = exponent A J ∧ OrbitPrices.ceiling K P < G ∧
    ∀ᶠ n : ℕ in atTop, ∃ s : Scale q P, s.b = q^n ∧
      s.X = Xval (s.b^A) ((s.b^A)^J) ∧ s.H.carrier.Nonempty ∧
      ∀ g : Gal(K/ℚ), ∃ t ∈ s.H.carrier,
        height (copies (s.core.primes (t / s.X)) (count (scaleModulus s) g)) <
        precision K (scaleModulus s) * (log q / Module.finrank ℚ K + (s.b:ℝ) / s.m)

attribute [local instance] readKnowledge

/-- One prime is fixed before all physical exponents and real budgets.
In the sufficiency direction the circuit supplier is queried only at G. -/
theorem price_iff (K : Type) [Field K] [NumberField K] [IsGalois ℚ K] :
    ∃ q : ℕ, q.Prime ∧ 1000000 ≤ q ∧ ∀ A J : ℕ, 2 ≤ A → ∀ G : ℝ,
      Passes K q A J G ↔ lower (Module.finrank ℚ K) (exponent A J) < G := by
  obtain ⟨Q,hq⟩ := hasDigitPrimes K 1000000
  obtain ⟨H,D,h⟩ := OrbitGuard.sufficient Q
  refine ⟨Q.q,Q.prime_q,hq.le,?_⟩
  intro A J ha G
  have he := OrbitRescale.pos (J := J) ha
  rw [← choose_iff]
  constructor
  · rintro ⟨P,hj,hprice,hs⟩
    obtain ⟨_,s,_⟩ := hs.exists
    have hr := s.regH
    rw [s.m_eq,hj] at hr
    have ok := OrbitStrict.strict s.b_ge he P.c_pos hr
    exact ⟨P.c,P.c_pos,ok.1,ok.2,hprice⟩
  · rintro ⟨c,hc,h₁,h₂,hprice⟩
    let P : ScaleParams := ⟨exponent A J,he,c,hc⟩
    obtain ⟨C,hb⟩ := OrbitContext.from_circuits
      (OrbitJob.digit Fan.splitting Resonance.pulse Q hq.le P H D)
    have raw : OrbitCap.Raw K Q.q P := by
      refine h P ⟨C,?_⟩
      filter_upwards [hb G] with s hs
      obtain ⟨f,E,hE,hE',ι,hι,n,hn,V,a,y,w,b⟩ := hs
      exact ⟨f,E,hE,hE',ι,hι,n,hn,V,a,y,w,G,hprice,b⟩
    have hp := tendsto_pow_atTop_atTop_of_one_lt Q.prime_q.one_lt
    obtain ⟨_,_,hL⟩ := OrbitRegular.regular Q.prime_q.two_le he
    have hH := (OrbitStrict.eventual_iff he hc).mpr ⟨h₁,h₂⟩
    refine ⟨P,rfl,hprice,?_⟩
    filter_upwards [hp.eventually hH,hp.eventually hL,hp.eventually raw,
      hp.eventually (eventually_ge_atTop 2)] with n hr hl hur ht
    obtain ⟨B,hreg⟩ := hr
    obtain ⟨L,F,_,reg,_⟩ := hl
    have hpow := (pow_mul Q.q n (exponent A J)).symm
    let s : Scale Q.q P := ⟨Q.q^n,(Q.q^n)^P.J,n*P.J,ht,rfl,hpow,L,F,B,reg,hreg⟩
    refine ⟨s,rfl,OrbitRescale.scale ha J _,OrbitRegular.carrier ht he hc hreg,?_⟩
    intro g
    have hneg : ¬ BandExcess s.b s.m Q.q s.H s.core (Module.finrank ℚ K) (primeWeight g) :=
      hur _ hpow L F B reg hreg g
    rw [BandExcess] at hneg
    push Not at hneg
    obtain ⟨t,ht,hw⟩ := hneg
    exact ⟨t,ht,(exact_scale_pass s g ht).mpr hw⟩

theorem bound52 : 16765 < lower 24 52 ∧ lower 24 52 < 16766 := by
  have lo : 5.099 < edge 52 := by
    unfold edge
    exact lt_of_lt_of_le (Real.lt_sqrt_of_sq_lt (by norm_num)) (le_max_right ..)
  have hi : edge 52 < 5.09902 := by
    unfold edge
    exact max_lt (by norm_num) ((Real.sqrt_lt' (by norm_num : (0:ℝ)<5.09902)).mpr (by norm_num))
  have a := mul_lt_mul_of_pos_right lo (factor_pos 24)
  have b := mul_lt_mul_of_pos_right hi (factor_pos 24)
  unfold lower
  unfold factor at a b ⊢
  push_cast at a b ⊢
  constructor
  · linarith only [a, Real.log_three_gt_d9]
  · linarith only [b, Real.log_three_lt_d9]

theorem bound50 : 16440 < lower 24 50 ∧ lower 24 50 < 16441 := by
  have h : edge 50 = 5 := by
    have q : √((50:ℝ)/2) = 5 := (Real.sqrt_eq_iff_eq_sq (by norm_num) (by norm_num)).mpr (by norm_num)
    norm_num [edge,q]
  rw [lower,h,factor]
  push_cast
  constructor
  · linarith only [Real.log_three_gt_d9]
  · linarith only [Real.log_three_lt_d9]

theorem integer_iff {x : ℝ} {a : ℕ} (h : (a:ℝ) < x ∧ x < (a:ℝ) + 1) (N : ℕ) :
    x < (N:ℝ) ↔ a+1 ≤ N := by
  constructor
  · intro hn
    have : a < N := by exact_mod_cast (h.1.trans hn)
    omega
  · intro hn
    exact h.2.trans_le (by exact_mod_cast hn)

/-- The smallest feasible whole gains for the original degree-24
field at the two first physical exponents and multiplier two. -/
theorem cylinder :
    ∃ q : ℕ, q.Prime ∧ 1000000 ≤ q ∧ ∀ N : ℕ,
      (Passes Upper q 2 0 N ↔ 16441 ≤ N) ∧
      (Passes Upper q 2 1 N ↔ 16766 ≤ N) := by
  obtain ⟨q,hq,hl,h⟩ := price_iff Upper
  refine ⟨q,hq,hl,fun N => ?_⟩
  rw [h 2 0 (by decide),h 2 1 (by decide),upper_finrank,
    show exponent 2 0 = 50 by rfl, show exponent 2 1 = 52 by rfl]
  exact ⟨integer_iff (a := 16440) (by norm_num; exact bound50) N,
    integer_iff (a := 16765) (by norm_num; exact bound52) N⟩

end
end FieldTarget.OrbitTuned

#print axioms FieldTarget.OrbitTuned.factor_pos
#print axioms FieldTarget.OrbitTuned.inverse
#print axioms FieldTarget.OrbitTuned.expression
#print axioms FieldTarget.OrbitTuned.choose_iff
#print axioms FieldTarget.OrbitTuned.price_iff
#print axioms FieldTarget.OrbitTuned.bound52
#print axioms FieldTarget.OrbitTuned.bound50
#print axioms FieldTarget.OrbitTuned.integer_iff
#print axioms FieldTarget.OrbitTuned.cylinder
