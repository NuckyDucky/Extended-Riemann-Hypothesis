import TurnFront

/-!
An upper estimate on closed integer intervals with a fixed nonnegative majorant.
The prefix identity and the induction for partial_sum follow PhaseAbel29.lean
in work/phase-abel29 (lines 10–48). The following transfer uses
left-closed prime windows and permits every exponent 0 < κ ≤ 1.
-/
noncomputable section
namespace PrimeOrb.Continuous
open Real Filter Finset OrbArithmetic.Sharp
open scoped Classical Topology
set_option maxHeartbeats 1200000
set_option maxRecDepth 6000
def D (d : ℕ → ℝ) (n : ℕ) := (∑ i ∈ Finset.Icc 1 n, d i) - n

lemma D_step (d : ℕ → ℝ) (n : ℕ) :
    d (n+1) = 1 + D d (n+1) - D d n := by
  unfold D
  rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ n+1),Nat.cast_add,Nat.cast_one]
  ring

theorem partial_sum (d : ℕ → ℝ) {a b : ℕ} (ha : 1 ≤ a) (hab : a ≤ b)
    {e : ℝ} (he : 0 ≤ e) (hd : ∀ k, a-1 ≤ k → k ≤ b → |D d k| ≤ e*k) :
    (∑ i ∈ Finset.Icc a b, d i / i) ≤
      (1+e)*(Real.log b-Real.log a)+1/a+e+D d b/b := by
  induction b, hab using Nat.le_induction with
  | base =>
    have hp : 0 < (a:ℝ) := by exact_mod_cast ha
    have lo := (abs_le.mp (hd (a-1) le_rfl (by omega))).1
    have step := D_step d (a-1)
    rw [Nat.sub_add_cancel ha] at step
    rw [Nat.cast_sub ha,Nat.cast_one] at lo
    rw [Finset.Icc_self, Finset.sum_singleton, sub_self, mul_zero, zero_add]
    field_simp
    linarith
  | succ b hab ih =>
    have hp : 0 < (b:ℝ) := by exact_mod_cast ha.trans hab
    have hh := (abs_le.mp (hd b (by omega) (by omega))).2
    have hl := Real.log_le_sub_one_of_pos (div_pos hp (by positivity : 0 < (b:ℝ)+1))
    rw [Real.log_div hp.ne' (by positivity)] at hl
    have hlog : 1/((b:ℝ)+1) ≤ Real.log ((b:ℝ)+1) - Real.log b := by
      rw [show 1/((b:ℝ)+1) = 1 - b/((b:ℝ)+1) by field_simp;ring]
      linarith
    have inc : D d b / b + d (b+1) / ((b:ℝ)+1) ≤
        (1+e)*(Real.log ((b:ℝ)+1) - Real.log b) + D d (b+1)/((b:ℝ)+1) := by
      apply le_trans _ (add_le_add_left (mul_le_mul_of_nonneg_left hlog
        (by positivity : 0 ≤ 1+e)) _)
      rw [D_step d b]
      field_simp
      linarith
    rw [Finset.sum_Icc_succ_top (by omega : a ≤ b+1),Nat.cast_add,Nat.cast_one]
    linarith only [inc,ih (fun k hk h => hd k hk (by omega))]


/-- This condition may be imposed after any fixed finite exceptional set. -/
def covers (d : ℕ → ℝ) (N : ℕ) : Prop :=
  (∀ n : ℕ, N ≤ n → 0 ≤ d n) ∧
    ∀ p : Nat.Primes, N ≤ p.val → TurnMean.turn p ≤ d p.val / p.val

def prefixRate (d : ℕ → ℝ) (κ : ℝ) : Prop :=
  ∀ t : ℝ, 0 < t → t < κ → ∀ᶠ k : ℕ in atTop,
    |D d k| ≤ exp (-t*log k) * k

theorem primes_below_closed {d : ℕ → ℝ} {N : ℕ} (hd : covers d N)
    {y c : ℝ} (hc : 0 ≤ c) (hn : N ≤ ⌈exp y⌉₊) :
    cut TurnMean.turn (y+c) - cut TurnMean.turn y ≤
      ∑ n ∈ Finset.Icc ⌈exp y⌉₊ ⌊exp (y+c)⌋₊, d n / n := by
  let A := lower (y+c) \ lower y
  have eq : ∑ p ∈ A, TurnMean.turn p = cut TurnMean.turn (y+c) - cut TurnMean.turn y :=
    sum_sdiff_eq_sub fun _ hp => mem_lower.mpr
      ((mem_lower.mp hp).trans_le (le_add_of_nonneg_right hc))
  have sub (p : Nat.Primes) (hp : p ∈ A) :
      p.val ∈ Finset.Icc ⌈exp y⌉₊ ⌊exp (y+c)⌋₊ := by
    unfold A at hp
    rw [Finset.mem_sdiff,mem_lower,mem_lower,not_lt] at hp
    rw [Finset.mem_Icc,Nat.ceil_le,Nat.le_floor_iff (exp_pos _).le]
    exact ⟨(le_log_iff_exp_le (ppos p)).mp hp.2, (log_le_iff_le_exp (ppos p)).mp hp.1.le⟩
  rw [← eq]
  calc
    _ ≤ ∑ p ∈ A, d p.val / p.val :=
      sum_le_sum fun p hp => hd.2 p (hn.trans (Finset.mem_Icc.mp (sub p hp)).1)
    _ = ∑ n ∈ A.image (fun p => p.val), d n / n :=
      by
        symm
        apply Finset.sum_image
        intro p _ q _ h
        exact Subtype.ext h
    _ ≤ _ := by
      apply sum_le_sum_of_subset_of_nonneg
      · exact Finset.image_subset_iff.mpr sub
      · intro n h _
        exact div_nonneg (hd.1 n (hn.trans (Finset.mem_Icc.mp h).1)) (by positivity)

theorem closed_upper (d : ℕ → ℝ) {a b : ℕ} (ha : 1 ≤ a) (hab : a ≤ b)
    {y c E : ℝ} (lo : exp y ≤ a) (hi : (b:ℝ) ≤ exp (y+c))
    (hh : 1/(a:ℝ) ≤ E) (he : 0 ≤ E)
    (hd : ∀ k, a-1 ≤ k → k ≤ b → |D d k| ≤ E*k) :
    (∑ i ∈ Finset.Icc a b, d i / i) ≤ c + (c+3)*E := by
  have ap : 0 < (a:ℝ) := by exact_mod_cast ha
  have bp : 0 < (b:ℝ) := by exact_mod_cast ha.trans hab
  have w : log b-log a ≤ c := by
    linarith only [(le_log_iff_exp_le ap).mpr lo,(log_le_iff_le_exp bp).mpr hi]
  have e : D d b/b ≤ E := (div_le_iff₀ bp).mpr (abs_le.mp (hd b (by omega) le_rfl)).2
  apply (partial_sum d ha hab he hd).trans
  linarith only [e, hh, mul_le_mul_of_nonneg_left w (by positivity : (0:ℝ) ≤ 1+E)]

theorem below_ceil {y : ℝ} (hy : 1 ≤ y) :
    exp (y-1) ≤ ((⌈exp y⌉₊-1:ℕ):ℝ) := by
  have hp : 1 ≤ ⌈exp y⌉₊ := Nat.one_le_ceil_iff.mpr (exp_pos _)
  have h : 1 ≤ exp (y-1) := one_le_exp_iff.mpr (sub_nonneg.mpr hy)
  have e : 2 * exp (y-1) ≤ exp y := by
    calc
      _ ≤ exp 1 * exp (y-1) := mul_le_mul_of_nonneg_right
        (by linarith only [add_one_le_exp (1:ℝ)]) (exp_pos _).le
      _ = _ := by rw [← exp_add]; ring_nf
  rw [Nat.cast_sub hp,Nat.cast_one]
  linarith only [e,h,Nat.le_ceil (exp y)]

/-- A signed summatory bound with its exact integer endpoint k = ceil(exp y)-1
is sufficient for every positive fixed width c. -/
theorem upper_of_prefix {d : ℕ → ℝ} {N : ℕ} {κ c t : ℝ} (hc : 0 < c)
    (hd : covers d N) (hk : κ ≤ 1) (rate : prefixRate d κ) (ht : 0 < t) (tk : t < κ) :
    ∀ᶠ y : ℝ in atTop,
      cut TurnMean.turn (y+c) - cut TurnMean.turn y ≤ c + exp (-t*y) := by
  obtain ⟨r,tr,rk⟩ := exists_between tk
  have rp := ht.trans tr
  obtain ⟨K,hK⟩ := eventually_atTop.mp (rate r rp rk)
  have lim : Tendsto (fun y : ℝ => exp (y-1)) atTop atTop :=
    by
      apply tendsto_exp_atTop.comp
      apply tendsto_atTop.2
      intro z
      filter_upwards [eventually_ge_atTop (z+1)] with y hy
      linarith
  filter_upwards [eventually_ge_atTop (1:ℝ),
    lim.eventually (eventually_ge_atTop ((max K N:ℕ):ℝ)),
    (tendsto_id.const_mul_atTop (sub_pos.mpr tr)).eventually
       (eventually_ge_atTop (log (c+3)+r))] with y hy hl hcost
  let a := ⌈exp y⌉₊
  let b := ⌊exp (y+c)⌋₊
  have ha : 1 ≤ a := Nat.one_le_ceil_iff.mpr (exp_pos _)
  have hn : max K N ≤ a-1 := Nat.cast_le.mp (hl.trans (below_ceil hy))
  refine (primes_below_closed hd hc.le ((le_max_right K N).trans (hn.trans
    (Nat.sub_le _ _)))).trans ?_
  by_cases hab : a ≤ b
  · let E := exp (-r*(y-1))
    have hE : 1/(a:ℝ) ≤ E := by
      rw [one_div]
      calc
        _ ≤ (exp y)⁻¹ := inv_anti₀ (exp_pos _) (Nat.le_ceil _)
        _ ≤ E := by
          rw [← exp_neg]
          apply exp_le_exp.mpr
          linarith only [mul_le_mul_of_nonneg_right (rk.le.trans hk) (sub_nonneg.mpr hy)]
    have hh (k : ℕ) (ka : a-1 ≤ k) (_ : k ≤ b) : |D d k| ≤ E*k := by
      have ey := (below_ceil hy).trans (Nat.cast_le.mpr ka)
      have kp := (exp_pos _).trans_le ey
      exact (hK k (((le_max_left K N).trans hn).trans ka)).trans
        (mul_le_mul_of_nonneg_right (exp_le_exp.mpr (mul_le_mul_of_nonpos_left
          ((le_log_iff_exp_le kp).mpr ey) (neg_nonpos.mpr rp.le))) (Nat.cast_nonneg _))
    refine (closed_upper d ha hab (Nat.le_ceil _) (Nat.floor_le (exp_pos _).le)
      hE (exp_pos _).le hh).trans (add_le_add_right ?_ _)
    rw [← log_le_log_iff (mul_pos (by positivity) (exp_pos _)) (exp_pos _),
      log_mul (by positivity) (exp_pos _).ne',log_exp,log_exp]
    change log (c+3) + r ≤ (r-t)*y at hcost
    linarith only [hcost]
  · rw [Finset.Icc_eq_empty hab,Finset.sum_empty]
    positivity

open OAI.NumberTheory.ExtendedRiemannHypothesis.Primes

/-- The nonnegative *prescribed* coefficients of Lemma 25.1. The identification
of their series with the logarithmic derivative is a separate assertion. -/
def presents (n : ℕ) (u : ℕ × ℕ) :=
  Nat.Prime u.1 ∧ 0 < u.2 ∧ n = u.1 ^ u.2

def localValue (p j : ℕ) : ℝ :=
  if p ≠ 23 ∧ Sextic.tag23 p = 2 ∧ ¬ 3 ∣ j then 3 * log p else 0

def coeff (n : ℕ) : ℝ :=
  if h : ∃ u, presents n u then localValue h.choose.1 h.choose.2 else 0

theorem coeff_power {p j : ℕ} (hp : p.Prime) (hj : 0 < j) :
    coeff (p^j) = localValue p j := by
  have h : ∃ u, presents (p^j) u := ⟨(p,j),hp,hj,rfl⟩
  rw [coeff,dite_eq_left h]
  obtain ⟨hr,hs,he⟩ := h.choose_spec
  obtain ⟨e,f⟩ := hp.pow_inj' hr hj.ne' hs.ne' he
  rw [← e,← f]

theorem coeff_off {n : ℕ} (h : ¬ ∃ p j : ℕ, p.Prime ∧ 0 < j ∧ n = p^j) :
    coeff n = 0 := by
  refine dite_eq_right ?_
  exact fun ⟨u,hu⟩ => h ⟨u.1,u.2,hu⟩

theorem coeff_nonneg (n : ℕ) : 0 ≤ coeff n := by
  unfold coeff
  split
  · rename_i h
    have hp := log_pos (show 1 < (h.choose.1:ℝ) by exact_mod_cast h.choose_spec.1.one_lt)
    unfold localValue
    split <;> positivity
  · exact le_rfl

theorem prime_identity (p : Nat.Primes) (hne : p.val ≠ 23) :
    TurnMean.turn p = (1-1/(p.val:ℝ)) * (coeff p.val / p.val) := by
  have ep : coeff p.val = localValue p.val 1 := by
    simpa only [pow_one] using coeff_power p.property (by decide : 0 < 1)
  have hp := ppos p
  rw [ep,TurnMean.turn,Sextic.average p hne,ClassRows.turn,dLog,localValue]
  by_cases tag : Sextic.tag23 p.val = 2
  · rw [if_pos tag, if_pos ⟨hne,tag,by decide⟩]
    field_simp
    ring
  · rw [if_neg tag, if_neg (fun h => tag h.2.1)]
    ring

theorem coeff_covers : covers coeff 24 := by
  refine ⟨fun n _ => coeff_nonneg n, ?_⟩
  intro p h
  rw [prime_identity p (by omega)]
  exact mul_le_of_le_one_left (div_nonneg (coeff_nonneg p.val) (ppos p).le)
    (sub_le_self _ (by positivity))

end PrimeOrb.Continuous
#print axioms PrimeOrb.Continuous.D_step
#print axioms PrimeOrb.Continuous.partial_sum
#print axioms PrimeOrb.Continuous.primes_below_closed
#print axioms PrimeOrb.Continuous.closed_upper
#print axioms PrimeOrb.Continuous.below_ceil
#print axioms PrimeOrb.Continuous.upper_of_prefix
#print axioms PrimeOrb.Continuous.coeff_power
#print axioms PrimeOrb.Continuous.coeff_off
#print axioms PrimeOrb.Continuous.coeff_nonneg
#print axioms PrimeOrb.Continuous.prime_identity
#print axioms PrimeOrb.Continuous.coeff_covers
