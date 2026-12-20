import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic

/-! Numeric part of the dyadic pair estimate for the discriminant 23 field.
The prime-tail, interval count and moment comparison are explicit inputs. -/
noncomputable section

namespace FieldTarget.CylinderThesis.PairGap

def height : ℝ := 4096
def radius : ℝ := 1 / (49 * height^6)
def amplify : ℝ := 77/64
def rate : ℝ := Real.exp (-(3/5)*Real.log 2)
def cost (n : ℕ) : ℝ := 4*(7*(n:ℝ)/6+25/9)*rate^n

lemma short_power (x : ℝ) (hx : 0 ≤ x) (n : ℕ) :
    (1+x)^n*(1-n*x) ≤ 1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, mul_assoc]
    push_cast
    refine le_trans (mul_le_mul_of_nonneg_left ?_ (by positivity)) ih
    nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) n) (sq_nonneg x)]

lemma block_power {x : ℝ} (hx : 0 ≤ x) {n k : ℕ}
    (h : (k:ℝ)*x = 1/98) (hn : n ≤ k*256) : (1+x)^n ≤ 14 := by
  have h₀ := short_power x hx k
  rw [h] at h₀
  have h₁ : (1+x)^k ≤ 98/97 := by linarith
  calc
    _ ≤ (1+x)^(k*256) := pow_le_pow_right₀ (by linarith) hn
    _ = ((1+x)^k)^256 := pow_mul _ _ _
    _ ≤ (98/97:ℝ)^256 := pow_le_pow_left₀ (by positivity) h₁ _
    _ ≤ 14 := by norm_num

theorem pair_powers {n : ℕ} (hn : n ≤ 2^79) :
    (1+radius)^n ≤ 14 ∧ (1+4*radius)^n ≤ 14^4 := by
  have hr : 0 ≤ radius := by norm_num [radius, height]
  refine ⟨block_power (k := 2^71) hr (by norm_num [radius, height]) (by omega), ?_⟩
  calc
    _ ≤ ((1+radius)^4)^n := by
      apply pow_le_pow_left₀ (by positivity)
      nlinarith [pow_nonneg hr 3, pow_nonneg hr 4, sq_nonneg radius]
    _ = ((1+radius)^n)^4 := by rw [← pow_mul, ← pow_mul, Nat.mul_comm]
    _ ≤ 14^4 := pow_le_pow_left₀ (by positivity)
      (block_power (k := 2^71) hr (by norm_num [radius, height]) (by omega)) _

theorem full_bound {n : ℕ} (hn : n ≤ 2^79) {L U g : ℝ}
    (hL : 0 ≤ L) (hU : 0 ≤ U) (hl : L ≤ 13/25) (hu : U ≤ 1/400)
    (h : |g| ≤ L^2+2*L*U*(1+radius)^n+U^2*(1+4*radius)^n) :
    |g| < 11/20 := by
  obtain ⟨hm,hf⟩ := pair_powers hn
  have hr : 0 ≤ radius := by norm_num [radius, height]
  calc
    _ ≤ _ := h
    _ ≤ (13/25:ℝ)^2+2*(13/25)*(1/400)*14+(1/400)^2*14^4 := by gcongr
    _ < _ := by norm_num

theorem rate_bounds : 0 < rate ∧ rate ≤ 2/3 ∧ rate^25 = 1/32768 := by
  have hp : 0 < rate := Real.exp_pos _
  have h5 : rate^5 = 1/8 := by
    unfold rate
    rw [← Real.exp_natCast_mul, show (↑(5:ℕ):ℝ)*(-(3/5)*Real.log 2) =
      -((↑(3:ℕ):ℝ)*Real.log 2) by ring, Real.exp_neg, Real.exp_natCast_mul,
      Real.exp_log (by norm_num)]
    norm_num
  refine ⟨hp,?_,?_⟩
  · by_contra! h
    have : (2/3:ℝ)^5 < rate^5 := pow_lt_pow_left₀ h (by norm_num) (by norm_num)
    linarith
  · rw [show (25:ℕ) = 5*5 by norm_num, pow_mul, h5]
    norm_num

theorem tail_cost {n : ℕ} (hn : 25 ≤ n) :
    cost n ≤ 1/250 ∧ cost n * amplify^n ≤ 103/250 := by
  obtain ⟨hr,h,h25⟩ := rate_bounds
  have ha : 0 < amplify := by norm_num [amplify]
  induction n, hn using Nat.le_induction with
  | base =>
    unfold cost amplify
    rw [h25]
    norm_num
  | succ n hn ih =>
    have p : 0 ≤ cost n := by unfold cost; positivity
    have step : cost (n+1) ≤ (26/25)*(2/3)*cost n := by
      have hn' : (25:ℝ) ≤ n := by exact_mod_cast hn
      unfold cost
      rw [pow_succ]
      push_cast
      calc
        _ ≤ (26/25*(4*(7*(n:ℝ)/6+25/9)))*(rate^n*(2/3)) := by
          exact mul_le_mul (by linarith)
            (mul_le_mul_of_nonneg_left h (by positivity)) (by positivity) (by positivity)
        _ = _ := by ring
    constructor
    · linarith [ih.1]
    · rw [pow_succ]
      refine le_trans (mul_le_mul_of_nonneg_right step (by positivity)) ?_
      have hp := mul_nonneg p (pow_nonneg ha.le n)
      have hprev := ih.2
      unfold amplify at hp hprev ⊢
      linarith

theorem dyadic_budget {n : ℕ} (hn : 25 ≤ n) {g G E M : ℝ}
    (hg : |g| < 11/20) (he : 0 ≤ E) (he' : E ≤ cost n)
    (hm : M ≤ 209/400)
    (herr : |G-g| ≤ (2*M*E+E^2)*amplify^n) : |G| < 1 := by
  have ha : 0 < amplify := by norm_num [amplify]
  obtain ⟨h₁,h₂⟩ := tail_cost hn
  have hcost : E * amplify^n ≤ 103/250 :=
    (mul_le_mul_of_nonneg_right he' (by positivity)).trans h₂
  calc
    |G| ≤ |G-g| + |g| := by simpa using abs_add_le (G-g) g
    _ ≤ (2*M*E+E^2)*amplify^n+11/20 := add_le_add herr hg.le
    _ = (2*M+E)*(E*amplify^n)+11/20 := by ring
    _ ≤ (2*(209/400:ℝ)+1/250)*(103/250)+11/20 := by
      exact add_le_add (mul_le_mul (by linarith) hcost
        (by positivity) (by norm_num)) le_rfl
    _ < 1 := by norm_num

end FieldTarget.CylinderThesis.PairGap
