import Arithmetic30
import Mathlib.NumberTheory.Chebyshev

namespace OrbCofactor30
open Finset Filter Topology OrbComposite30 OrbExact30
open scoped Classical
noncomputable section

def rate : ℝ := 13/4
theorem rate_pos : 0 < rate := by norm_num [rate]

/-- The dyadic transfer at the exact plane exponent. -/
theorem lattice (T : ℝ → ℝ) (L C : ℝ)
    (ht : Tendsto T atTop (𝓝 L))
    (hd : ∀ y : ℝ, 1 ≤ y → |T (2*y) - T y| ≤ C / y^rate)
    {y : ℝ} (hy : 1 ≤ y) :
    |T y - L| ≤ (C / (1-((2:ℝ)^rate)⁻¹)) / y^rate := by
  let f (n : ℕ) := (2:ℝ)^n*y
  have h₀ : 0 < y := by linarith
  have hf : Tendsto f atTop atTop :=
    (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℝ)<2)).atTop_mul_const h₀
  have hr : ((2:ℝ)^rate)⁻¹ < 1 := inv_lt_one_of_one_lt₀
    (Real.one_lt_rpow (by norm_num) rate_pos)
  have hs (n : ℕ) : dist ((T ∘ f) n) ((T ∘ f) (n+1)) ≤
      C / y^rate * (((2:ℝ)^rate)⁻¹)^n := by
    have hfn : 1 ≤ f n := one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by norm_num)) hy
    rw [dist_comm,Real.dist_eq,Function.comp_apply,Function.comp_apply,
      show f (n+1) = 2*f n by unfold f; rw [pow_succ]; ring]
    refine (hd _ hfn).trans_eq ?_
    unfold f
    rw [Real.mul_rpow (by positivity) h₀.le,← Real.rpow_natCast_mul (by norm_num : (0:ℝ) ≤ 2),
      mul_comm (n:ℝ) rate,Real.rpow_mul_natCast (by norm_num : (0:ℝ) ≤ 2),inv_pow]
    simp only [div_eq_mul_inv,mul_inv_rev]
    ring
  have hh := dist_le_of_le_geometric_of_tendsto₀ _ _ hr hs (ht.comp hf)
  simpa [Function.comp_def,f,Real.dist_eq,div_right_comm C (y^rate)] using hh

theorem cheb {S : Finset ℕ} {x : ℝ} (hx : 0 ≤ x)
    (hS : ∀ p ∈ S, Nat.Prime p ∧ (p:ℝ) ≤ x) :
    ∑ p ∈ S, Real.log p ≤ Real.log 4 * x := by
  refine le_trans ?_ (Chebyshev.theta_le_log4_mul_x hx)
  unfold Chebyshev.theta
  refine sum_le_sum_of_subset_of_nonneg (fun p hp => ?_) (fun p hp _ => ?_)
  · obtain ⟨h,h'⟩ := hS p hp
    exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨h.pos,Nat.le_floor h'⟩,h⟩
  · exact Real.log_nonneg (by exact_mod_cast (mem_filter.mp hp).2.one_lt.le)

def bin (p : ℕ) := ⌊Real.log p⌋₊
def loss (a : ℝ) (p : ℕ) := Real.log p / ((p:ℝ)*(1+Real.log p)^a)
def major (a : ℝ) (n : ℕ) := Real.log 4 * Real.exp 1 / ((n:ℝ)+1)^a

theorem block (S : Finset ℕ) (hS : ∀ p ∈ S, Nat.Prime p)
    (n : ℕ) {a : ℝ} (ha : 1 < a) :
    ∑ p ∈ S with bin p = n, loss a p ≤ major a n := by
  let A := S.filter fun p => bin p = n
  have info (p : ℕ) (hp : p ∈ A) : Nat.Prime p ∧ (n:ℝ) ≤ Real.log p ∧
      (p:ℝ) ≤ Real.exp ((n:ℝ)+1) := by
    obtain ⟨h,h'⟩ := mem_filter.mp hp
    have ht := hS _ h
    have hl : 0 ≤ Real.log p := Real.log_nonneg (by exact_mod_cast ht.one_lt.le)
    rw [← h']
    exact ⟨ht,Nat.floor_le hl,(Real.log_le_iff_le_exp (by exact_mod_cast ht.pos)).mp
      (Nat.lt_floor_add_one _).le⟩
  let d := Real.exp n * ((n:ℝ)+1)^a
  have hd : 0 < d := by unfold d; positivity
  calc
    _ ≤ ∑ p ∈ A, Real.log p / d := by
      refine sum_le_sum fun p hp => ?_
      obtain ⟨ht,hl,_⟩ := info p hp
      have ht' : 0 < (p:ℝ) := by exact_mod_cast ht.pos
      exact div_le_div_of_nonneg_left (by linarith [Nat.cast_nonneg (α:=ℝ) n]) hd
        (mul_le_mul ((Real.exp_le_exp.mpr hl).trans_eq (Real.exp_log ht'))
          (Real.rpow_le_rpow (by positivity) (by linarith) (by linarith))
          (by positivity) ht'.le)
    _ = (∑ p ∈ A, Real.log p) / d := by rw [sum_div]
    _ ≤ Real.log 4 * Real.exp ((n:ℝ)+1) / d :=
      div_le_div_of_nonneg_right (cheb (by positivity) fun p hp =>
        ⟨(info p hp).1,(info p hp).2.2⟩) hd.le
    _ = _ := by
      unfold d major
      rw [Real.exp_add]
      field_simp

theorem major_sum {a : ℝ} (ha : 1 < a) : Summable (major a) := by
  have h := (summable_nat_add_iff 1).mpr (Real.summable_one_div_nat_rpow.mpr ha)
  unfold major
  simpa [div_eq_mul_inv] using h.mul_left (Real.log 4 * Real.exp 1)

/-- A genuine uniform bound, independent of the support cutoff. -/
theorem log_saving (S : Finset ℕ) (hS : ∀ p ∈ S, Nat.Prime p)
    {a : ℝ} (ha : 1 < a) :
    ∑ p ∈ S, loss a p ≤ ∑' n, major a n := by
  rw [← sum_fiberwise_of_maps_to (fun i => mem_image_of_mem bin (s:=S) (a:=i))]
  exact (sum_le_sum (fun n _ => block S hS n ha)).trans
    ((major_sum ha).sum_le_tsum _ (fun n _ => by
      unfold major
      exact div_nonneg (mul_nonneg (Real.log_nonneg (by norm_num)) (by positivity)) (by positivity)))

def exponent (ε : ℝ) := 1 + ε/4
theorem exact_loss {p : ℕ} (hp : p.Prime) (ε : ℝ) :
    Real.log p / Real.sqrt p / (U ε p)^rate = loss (exponent ε) p := by
  have ht : (1:ℝ) ≤ p := by exact_mod_cast hp.one_lt.le
  have h₀ : 0 < (p:ℝ) := by linarith
  have hl : 0 < 1 + Real.log p := by linarith [Real.log_nonneg ht]
  unfold U loss
  rw [Real.mul_rpow (by positivity) (by positivity),← Real.rpow_mul h₀.le,
    ← Real.rpow_mul hl.le,show 2/13*rate=1/2 by norm_num [rate],
    show (4+ε)/13*rate=exponent ε by unfold rate exponent; ring,← Real.sqrt_eq_rpow]
  rw [div_div,← mul_assoc,Real.mul_self_sqrt h₀.le]

#print axioms rate_pos
#print axioms lattice
#print axioms cheb
#print axioms block
#print axioms major_sum
#print axioms log_saving
#print axioms exact_loss

structure Decay (T : ℝ → ℝ) (L C : ℝ) : Prop where
  nonneg : 0 ≤ C
  bound : ∀ y : ℝ, 1 ≤ y → |T y - L| ≤ C/y^rate

variable {T : ℝ → ℝ} {L C : ℝ}

theorem truncation {p : ℕ} (hp : p.Prime) {ε : ℝ} (he : 0 < ε)
    (ht : Decay T L C) (x : ℝ) :
    |T x - T (min x (U ε p))| ≤ 2*C / (U ε p)^rate := by
  have h : (1:ℝ) ≤ p := by exact_mod_cast hp.one_lt.le
  have hu : 1 ≤ U ε p := one_le_mul_of_one_le_of_one_le
    (Real.one_le_rpow h (by norm_num))
    (Real.one_le_rpow (by linarith [Real.log_nonneg h]) (by positivity))
  have h₀ : 0 < U ε p := by linarith
  rcases le_total x (U ε p) with hx|hx
  · rw [min_eq_left hx,sub_self,abs_zero]
    exact div_nonneg (mul_nonneg (by norm_num) ht.nonneg) (by positivity)
  rw [min_eq_right hx]
  have hb := (ht.bound x (hu.trans hx)).trans
    (div_le_div_of_nonneg_left ht.nonneg (by positivity : 0 < (U ε p)^rate)
      (Real.rpow_le_rpow h₀.le hx rate_pos.le))
  have ha := ht.bound _ hu
  rw [mul_div_assoc]
  rw [abs_le] at hb ha ⊢
  constructor <;> linarith

theorem prime_error (S : Finset ℕ) (hS : ∀ p ∈ S, Nat.Prime p)
    (A : ℕ → ℝ) (hA : ∀ p ∈ S, |A p| ≤ 2*Real.log p)
    {ε : ℝ} (he : 0 < ε) (ht : Decay T L C) (X : ℝ) :
    |∑ p ∈ S, A p / Real.sqrt p * (T (X/p) - T (min (X/p) (U ε p)))| ≤
      4*C * ∑' n, major (exponent ε) n := by
  refine (abs_sum_le_sum_abs _ _).trans ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_left
    (log_saving S hS (show 1 < exponent ε by unfold exponent; linarith))
    (mul_nonneg (by norm_num : (0:ℝ)≤4) ht.nonneg))
  rw [mul_sum]
  refine sum_le_sum fun p hp => ?_
  rw [abs_mul,abs_div,abs_of_nonneg (Real.sqrt_nonneg _),← exact_loss (hS p hp)]
  refine (mul_le_mul (div_le_div_of_nonneg_right (hA p hp) (Real.sqrt_nonneg _))
    (truncation (hS p hp) he ht _) (abs_nonneg _)
    (div_nonneg ((abs_nonneg _).trans (hA p hp)) (Real.sqrt_nonneg _))).trans_eq ?_
  ring

theorem square_factor {p X : ℝ} (hp : 0 < p) (hx : p ≤ Real.sqrt X) :
    1 / (X/p^2)^rate ≤ p / Real.sqrt X := by
  have hX : 0 < X := Real.sqrt_pos.mp (hp.trans_le hx)
  have h : 1 ≤ Real.sqrt X/p := (le_div_iff₀ hp).mpr (by linarith)
  have he : (Real.sqrt X/p)^2 = X/p^2 := by rw [div_pow,Real.sq_sqrt hX.le]
  have hu : Real.sqrt X/p ≤ (X/p^2)^rate := by
    rw [← he,← Real.rpow_natCast_mul (by positivity : 0 ≤ Real.sqrt X/p)]
    exact Real.self_le_rpow_of_one_le h (by norm_num [rate])
  exact (one_div_le_one_div_of_le (by positivity) hu).trans_eq (by rw [one_div,inv_div])

theorem square_error (S : Finset ℕ) (hS : ∀ p ∈ S, Nat.Prime p)
    (A : ℕ → ℝ) (hA : ∀ p ∈ S, |A p| ≤ 2*Real.log p)
    (ht : Decay T L C) {X : ℝ} (hx : 0 < X) (hs : ∀ p ∈ S, (p:ℝ) ≤ Real.sqrt X) :
    |∑ p ∈ S, A p / p * (T (X/(p:ℝ)^2) - L)| ≤ 2*C * Real.log 4 := by
  have hr := Real.sqrt_pos.mpr hx
  have hc := ht.nonneg
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ p ∈ S, 2*C / Real.sqrt X * Real.log p := by
      refine sum_le_sum fun p hp => ?_
      have h : 0 < (p:ℝ) := by exact_mod_cast (hS _ hp).pos
      have h₀ : 1 ≤ X/(p:ℝ)^2 := by
        rw [le_div_iff₀ (by positivity),one_mul]
        nlinarith [hs p hp,Real.sq_sqrt hx.le]
      have ha := ht.bound _ h₀
      have hu := mul_le_mul_of_nonneg_left (square_factor h (hs p hp)) hc
      rw [← mul_div_assoc,mul_one] at hu
      rw [abs_mul,abs_div,abs_of_pos h]
      refine (mul_le_mul (div_le_div_of_nonneg_right (hA p hp) h.le) (ha.trans hu)
        (abs_nonneg _) (div_nonneg ((abs_nonneg _).trans (hA p hp)) h.le)).trans_eq ?_
      field_simp
    _ ≤ _ := by
      rw [← mul_sum]
      refine (mul_le_mul_of_nonneg_left (cheb hr.le fun p hp => ⟨hS p hp,hs p hp⟩)
        (by positivity : 0 ≤ 2*C / Real.sqrt X)).trans_eq ?_
      field_simp

#print axioms truncation
#print axioms prime_error
#print axioms square_factor
#print axioms square_error
end
end OrbCofactor30

namespace OrbCofactor30
open Finset Filter Topology OrbComposite30 OrbExact30
open scoped Classical
noncomputable section

def slice (R : ℝ) (Φ : ℝ → ℝ) (F : ℕ → ℝ) (y : ℝ) :=
  ∑ k ∈ indices R y, F k / Real.sqrt k * Φ (Real.log (k/y))

theorem mem_indices {R y : ℝ} {k : ℕ} :
    k ∈ indices R y ↔ 2 ≤ k ∧ (k:ℝ) < R*y := by
  simp only [indices,mem_filter,mem_Icc]
  exact ⟨fun h => ⟨h.1.1,h.2⟩,fun h => ⟨⟨h.1,Nat.le_floor h.2.le⟩,h.2⟩⟩

theorem small_zero {R y : ℝ} (hr : 0 < R) (hr' : R < 2)
    (hy : y ≤ 1) (Φ : ℝ → ℝ) (F : ℕ → ℝ) : slice R Φ F y = 0 := by
  unfold slice
  refine sum_eq_zero fun k hk => ?_
  obtain ⟨hl,hu⟩ := mem_indices.mp hk
  have hl' : (2:ℝ) ≤ k := by exact_mod_cast hl
  nlinarith

theorem global_bound {R L C : ℝ} {Φ : ℝ → ℝ} {F : ℕ → ℝ}
    (hr : 0 < R) (hr' : R < 2) (ht : Decay (slice R Φ F) L C) (y : ℝ) :
    |slice R Φ F y| ≤ |L|+C := by
  rcases le_total y 1 with h|h
  · rw [small_zero hr hr' h,abs_zero]
    exact add_nonneg (abs_nonneg _) ht.nonneg
  have hh := (ht.bound _ h).trans (div_le_self ht.nonneg (Real.one_le_rpow h rate_pos.le))
  rw [abs_le] at hh ⊢
  constructor <;> linarith [le_abs_self L,neg_le_abs L]

theorem powers_error {R L C : ℝ} {Φ : ℝ → ℝ} {F : ℕ → ℝ}
    (hr : 0 < R) (hr' : R < 2) (ht : Decay (slice R Φ F) L C)
    (S : Finset (ℕ × ℕ)) (A : ℕ → ℕ → ℝ)
    (hs : ∀ u ∈ S, 2 ≤ u.1 ∧ |A u.1 (u.2+3)| ≤ 2*Real.log u.1) (X : ℝ) :
    |∑ u ∈ S, A u.1 (u.2+3) / Real.sqrt ((u.1:ℝ)^(u.2+3)) *
        slice R Φ F (X/(u.1:ℝ)^(u.2+3))| ≤ 2*(|L|+C) * ∑' u, envelope u := by
  have hc := ht.nonneg
  refine (abs_sum_le_sum_abs _ _).trans ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (envelope_sum.sum_le_tsum S
    (fun u _ => by unfold envelope; positivity)) (by positivity : 0 ≤ 2*(|L|+C)))
  rw [mul_sum]
  refine sum_le_sum fun u hu => ?_
  obtain ⟨hl,ha⟩ := hs u hu
  rw [abs_mul,abs_div,abs_of_nonneg (Real.sqrt_nonneg _)]
  refine (mul_le_mul (div_le_div_of_nonneg_right ha (Real.sqrt_nonneg _))
    (global_bound hr hr' ht _) (abs_nonneg _)
    (div_nonneg ((abs_nonneg _).trans ha) (Real.sqrt_nonneg _))).trans ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (tail_bound u.1 u.2 hl)
    (by positivity : 0 ≤ 2*(|L|+C)))
  exact le_of_eq (by ring)

def raw (R : ℝ) (Φ : ℝ → ℝ) (A : ℕ → ℕ → ℝ) (F : ℕ → ℝ)
    (S : Finset ℕ) (j : ℕ) (X : ℝ) :=
  ∑ p ∈ S, A p j / Real.sqrt ((p:ℝ)^j) * slice R Φ F (X/(p:ℝ)^j)

def capped (R ε : ℝ) (Φ : ℝ → ℝ) (A : ℕ → ℕ → ℝ) (F : ℕ → ℝ)
    (S : Finset ℕ) (X : ℝ) :=
  ∑ p ∈ S, A p 1 / Real.sqrt p * slice R Φ F (min (X/p) (U ε p))

theorem replace_prime {R L C ε : ℝ} {Φ : ℝ → ℝ} {F : ℕ → ℝ}
    (ht : Decay (slice R Φ F) L C) (he : 0 < ε)
    (A : ℕ → ℕ → ℝ) (S : Finset ℕ) (hS : ∀ p ∈ S, Nat.Prime p)
    (ha : ∀ p ∈ S, |A p 1| ≤ 2*Real.log p) (X : ℝ) :
    |raw R Φ A F S 1 X - capped R ε Φ A F S X| ≤
      4*C * ∑' n, major (exponent ε) n := by
  simp only [raw,capped,pow_one,← sum_sub_distrib,← mul_sub]
  exact prime_error S hS (fun p => A p 1) ha he ht X

theorem replace_square {R L C X M m : ℝ} {Φ : ℝ → ℝ} {F : ℕ → ℝ}
    (hr : 0 < R) (hr' : R < 2) (ht : Decay (slice R Φ F) L C)
    (A : ℕ → ℕ → ℝ) (S : Finset ℕ) (hS : ∀ p ∈ S, Nat.Prime p)
    (ha : ∀ p ∈ S, |A p 2| ≤ 2*Real.log p) (hx : 0 < X)
    (hm : |(∑ p ∈ S.filter (fun p : ℕ => (p:ℝ) ≤ Real.sqrt X), A p 2 / p) - m*Real.log (Real.sqrt X)| ≤ M) :
    |raw R Φ A F S 2 X - L*m/2 * Real.log X| ≤ 2*C * Real.log 4 + |L| * M := by
  let P := S.filter fun p : ℕ => (p:ℝ) ≤ Real.sqrt X
  have he : raw R Φ A F S 2 X = ∑ p ∈ P, A p 2 / p * slice R Φ F (X/(p:ℝ)^2) := by
    unfold raw P
    rw [sum_filter]
    refine sum_congr rfl fun p hp => ?_
    rw [Real.sqrt_sq (by positivity)]
    split_ifs with h
    · rfl
    · have hh : Real.sqrt X < p := lt_of_not_ge h
      have h₀ : 0 < (p:ℝ) := by exact_mod_cast (hS _ hp).pos
      have hu : X/(p:ℝ)^2 ≤ 1 := by
        rw [div_le_iff₀ (by positivity),one_mul]
        nlinarith [Real.sq_sqrt hx.le,Real.sqrt_nonneg X]
      rw [small_zero hr hr' hu,mul_zero]
  have hh := square_error P (fun p hp => hS p (mem_filter.mp hp).1) (fun p => A p 2)
    (fun p hp => ha p (mem_filter.mp hp).1) ht hx (fun p hp => (mem_filter.mp hp).2)
  have hb := mul_le_mul_of_nonneg_left hm (abs_nonneg L)
  rw [← abs_mul,Real.log_sqrt hx.le] at hb
  rw [he]
  simp only [mul_sub,sum_sub_distrib,← sum_mul] at hh
  unfold P at hh ⊢
  rw [abs_le] at hb hh ⊢
  constructor <;> linarith

#print axioms mem_indices
#print axioms small_zero
#print axioms global_bound
#print axioms powers_error
#print axioms replace_prime
#print axioms replace_square
end
end OrbCofactor30

namespace OrbCofactor30
open Finset Filter Topology OrbComposite30 OrbExact30
open scoped Classical
noncomputable section

def cost (D : ℕ → ℕ → ℝ) (p k : ℕ) := |D p k| / Real.sqrt ((p:ℝ)*k)

/-- The cost of any coefficient mismatch vanishing at coprime arguments is
uniformly bounded for the actual capped support. No estimate on D is needed. -/
theorem exceptions {R ε M : ℝ} (hr : 0 < R) (he : 0 < ε)
    (D : ℕ → ℕ → ℝ) (hd : ∀ p k : ℕ, p.Prime → p.Coprime k → D p k = 0)
    (Φ : ℝ → ℝ) (hm : 0 ≤ M) (hΦ : ∀ x, |Φ x| ≤ M) :
    ∃ K : ℝ, ∀ X : ℝ, ∀ S : Finset ℕ, (∀ p ∈ S, Nat.Prime p) →
      |∑ p ∈ S, ∑ k ∈ indices R (min (X/p) (U ε p)),
        D p k / Real.sqrt ((p:ℝ)*k) * Φ (Real.log (k / min (X/p) (U ε p)))| ≤ K := by
  obtain ⟨B,hB⟩ := large_product ε R he hr
  let I := Icc 2 ⌊B⌋₊
  refine ⟨∑ p ∈ I, ∑ k ∈ I, cost D p k * M,fun X S hS => ?_⟩
  have hcost (p k : ℕ) : 0 ≤ cost D p k * M := by unfold cost; positivity
  refine (abs_sum_le_sum_abs _ _).trans ?_
  let J (p : ℕ) := indices R (min (X/p) (U ε p))
  have hs (p : ℕ) (hp : p ∈ S) (k : ℕ) (hk : k ∈ J p) (hne : D p k ≠ 0) :
      p ∈ I ∧ k ∈ I := by
    obtain ⟨hl,hu⟩ := mem_indices.mp hk
    have ht := hS p hp
    have hp' : (2:ℝ) ≤ p := by exact_mod_cast ht.two_le
    have hk' : (2:ℝ) ≤ k := by exact_mod_cast hl
    have hb : (p:ℝ)*k ≤ B := by
      by_contra! hb
      have hlt := hB p k hp' hk' (hu.trans_le
        (mul_le_mul_of_nonneg_left (min_le_right _ _) hr.le)) hb
      have hn : k < p := by exact_mod_cast hlt
      exact hne (hd p k ht (ht.coprime_iff_not_dvd.mpr
        (Nat.not_dvd_of_pos_of_lt (by omega) hn)))
    exact ⟨mem_Icc.mpr ⟨ht.two_le,Nat.le_floor (by nlinarith : (p:ℝ) ≤ B)⟩,
      mem_Icc.mpr ⟨hl,Nat.le_floor (by nlinarith : (k:ℝ) ≤ B)⟩⟩
  calc
    _ ≤ ∑ p ∈ S, if p ∈ I then ∑ k ∈ I, cost D p k * M else 0 := by
      refine sum_le_sum fun p hp => ?_
      split_ifs with hpi
      · refine (abs_sum_le_sum_abs _ _).trans ?_
        refine le_trans (b := ∑ k ∈ J p with D p k ≠ 0, cost D p k * M) ?_
          (sum_le_sum_of_subset_of_nonneg (fun k hk =>
            (hs p hp k (mem_filter.mp hk).1 (mem_filter.mp hk).2).2) (fun k _ _ => hcost p k))
        rw [sum_filter]
        refine sum_le_sum fun k hk => ?_
        by_cases h : D p k = 0
        · simp [h]
        simp only [ite_eq_left h,abs_mul,abs_div,abs_of_nonneg (Real.sqrt_nonneg _)]
        exact mul_le_mul_of_nonneg_left (hΦ _) (by positivity)
      · have hz (k : ℕ) (hk : k ∈ J p) : D p k = 0 := by
          by_contra h
          exact hpi (hs p hp k hk h).1
        rw [sum_eq_zero (fun k hk => by rw [hz k hk]; simp),abs_zero]
    _ ≤ _ := by
      rw [← sum_filter]
      exact sum_le_sum_of_subset_of_nonneg (fun p hp => (mem_filter.mp hp).2)
        (fun p _ _ => sum_nonneg fun k _ => hcost p k)

#print axioms exceptions
end
end OrbCofactor30

namespace OrbCofactor30
open Finset OrbExact30
open scoped Classical
noncomputable section

def repsOne (n : ℕ) : Finset (ℤ × ℤ) :=
  ((Icc (-(n:ℤ)) n) ×ˢ (Icc (-(n:ℤ)) n)).filter fun z => OrbTheta30.Q₁ z = n
def secondCount (n : ℕ) : ℝ := (repsOne n).card

theorem second_exact (n : ℕ) (z : ℤ × ℤ) : z ∈ repsOne n ↔ OrbTheta30.Q₁ z = n := by
  rw [repsOne,mem_filter]
  refine ⟨And.right,fun he => ⟨?_,he⟩⟩
  have h := (OrbTheta30.forms z).2
  rw [he] at h
  unfold OrbTheta30.length at h
  rw [mem_product,mem_Icc,mem_Icc]
  omega

def total (n : ℕ) := (principalCount n + 2*secondCount n)/2
def char (n : ℕ) := (principalCount n - secondCount n)/2

theorem form_split (n : ℕ) (d : ℝ) :
    b d principalCount n = 1 - d/6*total n - d/3*char n := by
  unfold b total char
  ring

def discrepancy (d : ℝ) (p k : ℕ) :=
  (1 - d/6 * total p * total k - d/3 * char p * char k -
     b d principalCount (p*k)) * Real.log p

theorem arithmetic_cost {R ε M : ℝ} (hr : 0 < R) (he : 0 < ε)
    (d : ℝ) (Φ : ℝ → ℝ) (hm : 0 ≤ M) (hΦ : ∀ x, |Φ x| ≤ M)
    (hmul : ∀ p k : ℕ, p.Prime → p.Coprime k →
      total (p*k) = total p * total k ∧ char (p*k) = char p * char k) :
    ∃ K : ℝ, ∀ X : ℝ, ∀ S : Finset ℕ, (∀ p ∈ S, Nat.Prime p) →
      |∑ p ∈ S, ∑ k ∈ indices R (min (X/p) (OrbComposite30.U ε p)),
        discrepancy d p k / Real.sqrt ((p:ℝ)*k) *
          Φ (Real.log (k / min (X/p) (OrbComposite30.U ε p)))| ≤ K := by
  refine exceptions hr he _ ?_ Φ hm hΦ
  intro p k hp hk
  obtain ⟨ha,hc⟩ := hmul p k hp hk
  rw [discrepancy,form_split,ha,hc]
  ring

#print axioms second_exact
#print axioms form_split
#print axioms arithmetic_cost
end
end OrbCofactor30

namespace OrbCofactor30
open Finset OrbComposite30 OrbExact30 OrbCharacter30
open scoped Classical
noncomputable section

def primes (R X : ℝ) := (indices (R/2) X).filter Nat.Prime

def higherRead (R : ℝ) (Φ : ℝ → ℝ) (A : ℕ → ℕ → ℝ) (F : ℕ → ℝ)
    (H : Finset (ℕ × ℕ)) (X : ℝ) :=
  ∑ u ∈ H, A u.1 (u.2+3) / Real.sqrt ((u.1:ℝ)^(u.2+3)) *
        slice R Φ F (X/(u.1:ℝ)^(u.2+3))

def proper (R : ℝ) (Φ : ℝ → ℝ) (A : ℕ → ℕ → ℝ) (F : ℕ → ℝ)
    (H : Finset (ℕ × ℕ)) (X : ℝ) :=
  raw R Φ A F (primes R X) 1 X + raw R Φ A F (primes R X) 2 X + higherRead R Φ A F H X

structure Input (R : ℝ) (Φ : ℝ → ℝ) (A : ℕ → ℕ → ℝ) (F : ℕ → ℝ)
    (L m C M : ℝ) : Prop where
  lattice_bound : Decay (slice R Φ F) L C
  prime : ∀ p : ℕ, p.Prime → A p 1 = F p * Real.log p
  bound : ∀ p : ℕ, p.Prime → ∀ j : ℕ, 1 ≤ j → |A p j| ≤ 2*Real.log p
  mean : ∀ X : ℝ, 2 ≤ X →
    |(∑ p ∈ (primes R X).filter (fun p : ℕ => (p:ℝ) ≤ Real.sqrt X), A p 2 / p) - m*Real.log (Real.sqrt X)| ≤ M

def budget (ε L C M : ℝ) :=
  4*C * (∑' n, major (exponent ε) n) + (2*C * Real.log 4 + |L| * M)
  + 2*(|L|+C) * ∑' u, envelope u

variable {R ε L m C M : ℝ} {Φ : ℝ → ℝ} {A : ℕ → ℕ → ℝ} {F : ℕ → ℝ}

theorem field_error (hr : 0 < R) (hr' : R < 2) (he : 0 < ε)
    (h : Input R Φ A F L m C M) {X : ℝ} (hx : 2 ≤ X)
    (H : Finset (ℕ × ℕ)) (hH : ∀ u ∈ H, Nat.Prime u.1) :
    |proper R Φ A F H X - capped R ε Φ A F (primes R X) X - L*m/2*Real.log X| ≤
      budget ε L C M := by
  have hs : ∀ p ∈ primes R X, Nat.Prime p := fun p hp => (mem_filter.mp hp).2
  have ha := replace_prime h.lattice_bound he A _ hs
    (fun p hp => h.bound p (hs p hp) 1 le_rfl) X
  have hb := replace_square hr hr' h.lattice_bound A _ hs
    (fun p hp => h.bound p (hs p hp) 2 (by decide)) (by linarith : 0<X) (h.mean X hx)
  have hc := powers_error hr hr' h.lattice_bound H A
    (fun u hu => ⟨(hH u hu).two_le,h.bound _ (hH u hu) _ (by omega)⟩) X
  unfold proper higherRead budget
  rw [abs_le] at ha hb hc ⊢
  constructor <;> linarith

def rowSum (R ε : ℝ) (Φ : ℝ → ℝ) (D : ℕ → ℕ → ℝ) (X : ℝ) :=
  ∑ p ∈ primes R X, ∑ k ∈ indices R (min (X/p) (U ε p)),
        D p k / Real.sqrt ((p:ℝ)*k) * Φ (Real.log (k / min (X/p) (U ε p)))

theorem unfold_capped (h : Input R Φ A F L m C M) (X : ℝ) :
    capped R ε Φ A F (primes R X) X =
      rowSum R ε Φ (fun p k => F p * F k * Real.log p) X := by
  unfold capped rowSum
  refine sum_congr rfl fun p hp => ?_
  rw [h.prime p (mem_filter.mp hp).2,slice,mul_sum]
  refine sum_congr rfl fun k _ => ?_
  rw [Real.sqrt_mul (by positivity)]
  simp only [div_eq_mul_inv,mul_inv_rev]
  ring

def one (_ : ℕ) : ℝ := 1
def l₁ := (riemannZeta (1/2)).re - 1
def lA := (riemannZeta (1/2)).re * OrbCharacter30.L - 1
def lC := centralC - 1

theorem collapse {A₁ AA AC : ℕ → ℕ → ℝ}
    (h₁ : Input R Φ A₁ one l₁ 1 C M)
    (hA : Input R Φ AA total lA 2 C M)
    (hC : Input R Φ AC char lC 1 C M)
    (d X : ℝ) :
    capped R ε Φ A₁ one (primes R X) X - d/6 * capped R ε Φ AA total (primes R X) X -
    d/3 * capped R ε Φ AC char (primes R X) X - cofactorSum R ε d X Φ =
    rowSum R ε Φ (discrepancy d) X := by
  rw [unfold_capped h₁,unfold_capped hA,unfold_capped hC]
  unfold rowSum cofactorSum primes
  simp only [mul_sum,← sum_sub_distrib]
  refine sum_congr rfl fun p _ => ?_
  refine sum_congr rfl fun k _ => ?_
  unfold one discrepancy
  ring

set_option maxHeartbeats 600000 in
/-- §99.1. The residual hypothesis is at the full proper-divisor expansion
before capping, before removing higher powers and before extracting the log. -/
theorem cofactor {A₁ AA AC : ℕ → ℕ → ℝ} {d B E : ℝ}
    (hr : 0<R) (hr' : R<2) (he : 0<ε) (hd : 0 ≤ d)
    (hb : 0 ≤ B) (hΦ : ∀ x, |Φ x| ≤ B)
    (h₁ : Input R Φ A₁ one l₁ 1 C M)
    (hA : Input R Φ AA total lA 2 C M)
    (hC : Input R Φ AC char lC 1 C M)
    (hmul : ∀ p k : ℕ, p.Prime → p.Coprime k →
      total (p*k) = total p * total k ∧ char (p*k) = char p * char k)
    (H : ℝ → Finset (ℕ × ℕ)) (hH : ∀ X, ∀ u ∈ H X, Nat.Prime u.1)
    (hp : ∀ X : ℝ, 2 ≤ X →
      |read R X Φ (composite (1/2) d principalCount) +
      (proper R Φ A₁ one (H X) X - d/6 * proper R Φ AA total (H X) X -
       d/3 * proper R Φ AC char (H X) X)| ≤ E) :
    ∃ K : ℝ, ∀ X : ℝ, 2 ≤ X →
      |read R X Φ (composite (1/2) d principalCount) +
        cofactorSum R ε d X Φ + actual_kappa d * Real.log X| ≤ K := by
  obtain ⟨D,hD⟩ := arithmetic_cost hr he d Φ hb hΦ hmul
  refine ⟨E + D + budget ε l₁ C M + d/6*budget ε lA C M + d/3*budget ε lC C M,fun X hx => ?_⟩
  have h₀ : |rowSum R ε Φ (discrepancy d) X| ≤ D :=
    hD X _ (fun p hp => (mem_filter.mp hp).2)
  rw [← collapse h₁ hA hC] at h₀
  have h₁' := field_error hr hr' he h₁ hx _ (hH X)
  have hA' := field_error hr hr' he hA hx _ (hH X)
  have hC' := field_error hr hr' he hC hx _ (hH X)
  have h := hp X hx
  have hk : actual_kappa d = (l₁-d/3*lA-d/3*lC)/2 := rfl
  rw [hk]
  rw [abs_le] at h h₀ h₁' hA' hC' ⊢
  have ha := mul_le_mul_of_nonneg_left hA'.1 hd
  have hb' := mul_le_mul_of_nonneg_left hA'.2 hd
  have hc := mul_le_mul_of_nonneg_left hC'.1 hd
  have hd' := mul_le_mul_of_nonneg_left hC'.2 hd
  constructor <;> linarith only [h,h₀,h₁',ha,hb',hc,hd']

#print axioms field_error
#print axioms unfold_capped
#print axioms collapse
#print axioms cofactor
end
end OrbCofactor30

namespace OrbCofactor30
open Filter Topology
noncomputable section

/-- A uniform bound on short multiplicative increments already forces a
unique finite limit. No Mellin theorem is needed for existence or rate. -/
theorem existence (T : ℝ → ℝ) (C : ℝ) (hc : 0 ≤ C)
    (h : ∀ x y : ℝ, 1 ≤ x → x ≤ y → y ≤ 2*x → |T y - T x| ≤ C/x^rate) :
    ∃ L : ℝ, Tendsto T atTop (𝓝 L) ∧ Decay T L (C / (1-((2:ℝ)^rate)⁻¹)) := by
  let r := ((2:ℝ)^rate)⁻¹
  have hr : r < 1 := inv_lt_one_of_one_lt₀ (Real.one_lt_rpow (by norm_num) rate_pos)
  have hh (n : ℕ) : C / ((2:ℝ)^n)^rate = C * r^n := by
    unfold r
    rw [← Real.rpow_natCast_mul (by norm_num : (0:ℝ) ≤ 2),mul_comm (n:ℝ) rate,
      Real.rpow_mul_natCast (by norm_num : (0:ℝ) ≤ 2),inv_pow,div_eq_mul_inv]
  have hs (n : ℕ) : dist (T (2^n)) (T (2^(n+1))) ≤ C*r^n := by
    rw [dist_comm,Real.dist_eq,← hh,pow_succ]
    exact h _ _ (one_le_pow₀ (by norm_num)) (by linarith [show 0 ≤ (2:ℝ)^n by positivity])
      (by linarith)
  have hseq : CauchySeq (fun n : ℕ => T (2^n)) :=
    cauchySeq_of_le_geometric r C hr hs
  obtain ⟨L,hL⟩ := cauchySeq_tendsto_of_complete hseq
  have ht : Tendsto T atTop (𝓝 L) := by
    rw [Metric.tendsto_nhds]
    intro δ hδ
    have hq : Tendsto (fun n : ℕ => C*r^n) atTop (𝓝 0) := by
      have hr' : 0 ≤ r := by unfold r; positivity
      simpa using (tendsto_const_nhds (x:=C)).mul (tendsto_pow_atTop_nhds_zero_of_lt_one hr' hr)
    obtain ⟨N,hN⟩ := eventually_atTop.mp
      ((hq.eventually (gt_mem_nhds (half_pos hδ))).and
        ((Metric.tendsto_nhds.mp hL) (δ/2) (half_pos hδ)))
    filter_upwards [eventually_ge_atTop ((2:ℝ)^N)] with x hx
    obtain ⟨n,ha,hb⟩ := exists_nat_pow_near ((one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2)).trans hx)
      (by norm_num : (1:ℝ)<2)
    have hn : N ≤ n := by
      by_contra! hn
      exact hb.not_ge ((pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) (by omega : n+1≤N)).trans hx)
    obtain ⟨h₁,h₂⟩ := hN _ hn
    have hu := h _ _ (one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2)) ha
      (by rw [pow_succ] at hb; linarith)
    rw [hh,← Real.dist_eq] at hu
    exact (dist_triangle _ _ _).trans_lt ((add_lt_add (hu.trans_lt h₁) h₂).trans_eq (add_halves δ))
  refine ⟨L,ht,div_nonneg hc (sub_nonneg.mpr hr.le),?_⟩
  exact fun _ hy => lattice T L C ht (fun x hx => h _ _ hx (by linarith) le_rfl) hy

#print axioms existence
end
end OrbCofactor30

namespace OrbCofactor30
open Finset OrbExact30
open scoped Classical
noncomputable section

/-- At the paper's cutoff every prime up to √X lies in the outer sum. -/
theorem square_range {X : ℝ} (hx : 2 ≤ X) :
    ((primes ((16/15)^8) X).filter fun p : ℕ => (p:ℝ) ≤ Real.sqrt X) =
      (Ioc 0 ⌊Real.sqrt X⌋₊).filter Nat.Prime := by
  ext p
  simp only [primes,mem_filter,mem_indices,mem_Ioc]
  constructor
  · exact fun ⟨⟨_,hp⟩,hu⟩ => ⟨⟨hp.pos,Nat.le_floor hu⟩,hp⟩
  rintro ⟨⟨_,hl⟩,hp⟩
  have hu : (p:ℝ) ≤ Real.sqrt X := (Nat.le_floor_iff (Real.sqrt_nonneg X)).mp hl
  have h₀ : Real.sqrt X < (16/15)^8/2 * X := by
    have hz := Real.sq_sqrt (show 0 ≤ X by linarith)
    have h₁ : 7/5 ≤ Real.sqrt X := by nlinarith [Real.sqrt_nonneg X]
    nlinarith [mul_nonneg (sub_nonneg.mpr h₁) (Real.sqrt_nonneg X)]
  exact ⟨⟨⟨hp.two_le,hu.trans_lt h₀⟩,hp⟩,hu⟩

#print axioms square_range
end
end OrbCofactor30

