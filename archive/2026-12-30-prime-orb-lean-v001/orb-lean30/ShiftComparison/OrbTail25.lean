import OrbCoefficients30
import OrbOverlap25
import Mathlib.NumberTheory.Chebyshev

/-!
# The prime correction and the proper powers

I use the square-root bound for the difference between the two Chebyshev
functions. The same tail estimate applies to both parts of the error.
-/
noncomputable section
namespace PrimeOrb.Overlap25
open Real Finset
open ArithmeticFunction hiding log id
open PrimeOrb.Continuous
open scoped Classical
set_option maxHeartbeats 1100000
set_option maxRecDepth 5000

/-- Coefficient of the prime term before division by its argument. -/
def primeRow (n : ℕ) : ℝ := if n.Prime then (1-1/(n:ℝ))*coeff n else 0

def loss (n : ℕ) : ℝ := Λ n / n + if ¬ n.Prime then Λ n else 0

lemma loss_nonneg (n : ℕ) : 0 ≤ loss n := by
  unfold loss
  exact add_nonneg (div_nonneg vonMangoldt_nonneg (Nat.cast_nonneg _))
    (by split <;> simp)

lemma bound_coeff (n : ℕ) : coeff n ≤ 3 * Λ n := by
  by_cases h : ∃ p j : ℕ, p.Prime ∧ 0 < j ∧ n = p^j
  · obtain ⟨p,j,hp,hj,rfl⟩ := h
    rw [coeff_power hp hj,vonMangoldt_apply_pow hj.ne',vonMangoldt_apply_prime hp,localValue]
    split
    · exact le_rfl
    · exact mul_nonneg (by norm_num) (log_nonneg (by exact_mod_cast hp.one_le))
  rw [coeff_off h]
  exact mul_nonneg (by norm_num) vonMangoldt_nonneg

theorem loss_bound (n : ℕ) :
    0 ≤ coeff n - primeRow n ∧ coeff n - primeRow n ≤ 3 * loss n := by
  have hn := coeff_nonneg n
  have j := bound_coeff n
  have k : 0 ≤ Λ n / n := div_nonneg vonMangoldt_nonneg (Nat.cast_nonneg _)
  by_cases hp : n.Prime
  · have e : coeff n - primeRow n = coeff n/n := by
      rw [primeRow,ite_eq_left hp]; ring
    rw [e,loss,ite_eq_right (not_not.mpr hp),add_zero,← mul_div_assoc]
    exact ⟨div_nonneg hn (Nat.cast_nonneg _),div_le_div_of_nonneg_right j (Nat.cast_nonneg _)⟩
  rw [primeRow,ite_eq_right hp,loss,ite_eq_left hp,sub_zero]
  exact ⟨hn,by linarith only [j,k]⟩

lemma partial_psi {x : ℝ} (hx : 0 < x) {S : Finset ℕ}
    (h : ∀ n ∈ S, 0 < n ∧ (n:ℝ) ≤ x) :
    ∑ n ∈ S, Λ n ≤ (log 4+4)*x := by
  apply le_trans _ (Chebyshev.psi_le_const_mul_self hx.le)
  unfold Chebyshev.psi
  refine sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => vonMangoldt_nonneg)
  intro n hn
  exact mem_Ioc.mpr ⟨(h n hn).1,(Nat.le_floor_iff hx.le).mpr (h n hn).2⟩

theorem mass_loss :
    ∃ C : ℝ, 0 < C ∧ ∀ x : ℝ, 0 < x → ∀ S : Finset ℕ,
    (∀ n ∈ S, 0 < n ∧ (n:ℝ) ≤ x) → (∑ n ∈ S, loss n) ≤ C*√x := by
  obtain ⟨c,hc⟩ := Chebyshev.psi_sub_theta_le_mul_sqrt
  have hp : 0 < log 4 := log_pos (by norm_num)
  refine ⟨2*(log 4+4)+|c|,by positivity,?_⟩
  intro x hx S h
  have hs := sqrt_pos_of_pos hx
  have nonpr : (∑ n ∈ S, if ¬ n.Prime then Λ n else 0) ≤ |c| * √x := by
    rw [← sum_filter]
    apply le_trans _ ((hc x).trans (mul_le_mul_of_nonneg_right (le_abs_self c) hs.le))
    rw [Chebyshev.psi_sub_theta_eq_sum_not_prime]
    refine sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => vonMangoldt_nonneg)
    intro n hn
    obtain ⟨a,b⟩ := mem_filter.mp hn
    exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨(h n a).1,(Nat.le_floor_iff hx.le).mpr (h n a).2⟩,b⟩
  have corr : (∑ n ∈ S, Λ n / n) ≤ 2*(log 4+4)*√x := by
    have cmp : (∑ n ∈ S, Λ n / n) ≤
        ∑ n ∈ S, ((if (n:ℝ) ≤ √x then Λ n else 0) + Λ n / √x) := by
      apply sum_le_sum
      intro n hn
      by_cases h' : (n:ℝ) ≤ √x
      · rw [ite_eq_left h']
        have a : 1 ≤ (n:ℝ) := by exact_mod_cast (h n hn).1
        exact (div_le_self vonMangoldt_nonneg a).trans
          (le_add_of_nonneg_right (div_nonneg vonMangoldt_nonneg hs.le))
      rw [ite_eq_right h',zero_add]
      exact div_le_div_of_nonneg_left vonMangoldt_nonneg hs (le_of_not_ge h')
    rw [sum_add_distrib,← sum_filter,← sum_div] at cmp
    have a := partial_psi hs (S := S.filter fun n : ℕ => (n:ℝ) ≤ √x)
      (fun n hn => ⟨(h n (mem_filter.mp hn).1).1,(mem_filter.mp hn).2⟩)
    have b := div_le_div_of_nonneg_right (partial_psi hx h) hs.le
    have e : (log 4+4)*x / √x = (log 4+4)*√x := by
      rw [div_eq_iff hs.ne',mul_assoc,Real.mul_self_sqrt hx.le]
    rw [e] at b
    linarith only [cmp,a,b]
  unfold loss
  rw [sum_add_distrib]
  linarith only [nonpr,corr]

/-- Fourfold shells give a geometric ratio of one half. The bound is uniform
in the upper cutoff and for any finite subset above the lower cutoff. -/
theorem tail_bound :
    ∃ C : ℝ, 0 < C ∧ ∀ z : ℝ, 0 < z → ∀ S : Finset ℕ,
    (∀ n ∈ S, z ≤ (n:ℝ)) → (∑ n ∈ S, loss n/n) ≤ C/√z := by
  obtain ⟨C,hC,hM⟩ := mass_loss
  have h : ∀ k : ℕ, ∀ z : ℝ, 0 < z → ∀ S : Finset ℕ,
      (∀ n ∈ S, z ≤ (n:ℝ) ∧ (n:ℝ) < 4^k*z) → (∑ n ∈ S, loss n/n) ≤ 4*C/√z := by
    intro k
    induction k with
    | zero =>
      intro z hz S hS
      have e : S = ∅ := by
        refine eq_empty_iff_forall_notMem.mpr ?_
        intro n hn
        have b := (hS n hn).2
        rw [pow_zero,one_mul] at b
        exact b.not_ge (hS n hn).1
      rw [e,sum_empty]
      positivity
    | succ k ih =>
      intro z hz S hS
      let A := S.filter fun n : ℕ => (n:ℝ) < 4*z
      let B := S.filter fun n : ℕ => ¬ (n:ℝ) < 4*z
      have hz' : 0 < 4*z := by positivity
      have hi := ih (4*z) hz' B (by
        intro n hn
        obtain ⟨a,b⟩ := mem_filter.mp hn
        exact ⟨le_of_not_gt b,(hS n a).2.trans_eq (by rw [pow_succ,mul_assoc])⟩)
      have lo : (∑ n ∈ A, loss n/n) ≤ C*√(4*z)/z := by
        calc
          _ ≤ ∑ n ∈ A, loss n/z := sum_le_sum fun n hn =>
            div_le_div_of_nonneg_left (loss_nonneg _) hz (hS n (mem_filter.mp hn).1).1
          _ ≤ _ := by
            rw [← sum_div]
            apply div_le_div_of_nonneg_right _ hz.le
            apply hM _ hz'
            intro n hn
            obtain ⟨a,b⟩ := mem_filter.mp hn
            exact ⟨by exact_mod_cast hz.trans_le (hS n a).1,b.le⟩
      rw [← sum_filter_add_sum_filter_not S (fun n : ℕ => (n:ℝ) < 4*z)]
      apply (add_le_add lo hi).trans_eq
      rw [Real.sqrt_mul (by norm_num : (0:ℝ) ≤ 4),show √(4:ℝ) = 2 by rw [show (4:ℝ) = 2^2 by norm_num,Real.sqrt_sq (by norm_num : (0:ℝ) ≤ 2)]]
      have p := sqrt_pos_of_pos hz
      have e : C*(2*√z)/z = 2*C/√z := by
        rw [div_eq_div_iff hz.ne' p.ne']
        linear_combination (2*C) * (Real.sq_sqrt hz.le)
      rw [e]
      ring
  refine ⟨4*C,by positivity,?_⟩
  intro z hz S hS
  obtain ⟨k,hk⟩ := pow_unbounded_of_one_lt ((S.sup id : ℕ) / z) (by norm_num : (1:ℝ) < 4)
  refine h k z hz S ?_
  intro n hn
  have le : n ≤ S.sup id := le_sup (f := id) hn
  exact ⟨hS n hn,(Nat.cast_le.mpr le).trans_lt ((div_lt_iff₀ hz).mp hk)⟩

#print axioms bound_coeff
#print axioms loss_bound
#print axioms mass_loss
#print axioms tail_bound

open OAI.NumberTheory.ExtendedRiemannHypothesis Primes
open OrbArithmetic OrbArithmetic.Peak OrbArithmetic.Points OrbArithmetic.Sharp
open PrimeOrb.TurnMean PrimeOrb.TurnRays
open MeasureTheory
variable {q : ℕ} {P : ScaleParams} (s : Scale q P) {l r : ℝ}

def low (s : Scale q P) (r : ℝ) := s.X * exp (-r) / s.b

lemma low_pos (r : ℝ) : 0 < low s r := by
  have hp := s.X_pos
  have b := s.b_pos
  unfold low
  positivity

lemma lower_cut (l r : ℝ) {n : ℕ} (hn : 0 < n)
    (hx : phi s.core l r (log (n/s.X)) ≠ 0) : low s r ≤ n := by
  have hs : log (n/s.X) ∈ Set.Icc (left s r) (right s l) :=
    Classical.byContradiction fun h => hx (support s l r h)
  have xp := s.X_pos
  have bp : 0 < (s.b:ℝ) := by exact_mod_cast s.b_pos
  have a := (le_log_iff_exp_le (by positivity : (0:ℝ) < n/s.X)).mp hs.1
  rw [left,show -log (s.b:ℝ)-r = -r-log s.b by ring,exp_sub,exp_log bp,
    le_div_iff₀ xp] at a
  exact le_trans (le_of_eq (by unfold low; ring)) a

lemma active_prime (inside : Set.Ioc l r ⊆ logs s.H) (p : Nat.Primes)
    (hx : phi s.core l r (log (p.val/s.X)) ≠ 0) : p.val ≠ 23 := by
  have nonempty : (Set.Ioc l r ∩ translate (logs s.core) (log (p.val/s.X))).Nonempty := by
    by_contra h
    exact hx (by rw [overlap,Set.not_nonempty_iff_eq_empty.mp h,measureReal_empty])
  obtain ⟨y,hy,hy'⟩ := nonempty
  apply Paper.not_ramified (s := s) (p := p) (u := exp y) (inside hy)
  change exp (y+log (p.val/s.X)) ∈ s.core.carrier at hy'
  rw [exp_add,exp_log (div_pos (ppos p) s.X_pos)] at hy'
  rw [s.core.mem_primes,show exp y / s.X * p.val = exp y * (p.val/s.X) by ring]
  exact hy'

theorem prime_test (inside : Set.Ioc l r ⊆ logs s.H) :
    discrepancy s l r = sumTest s l r primeRow - (r-l)*s.core.logLength := by
  let U := upTo (limit s l)
  let F := fun n : ℕ => primeRow n / n * phi s.core l r (log (n/s.X))
  have xp := s.X_pos
  have cmp : U.image (fun p => p.val) ⊆ Finset.Icc 1 (endN s l) := by
    refine image_subset_iff.mpr ?_
    intro p hp
    have a := mem_upTo.mp hp
    unfold loc limit at a
    refine mem_Icc.mpr ⟨p.property.pos,(Nat.le_floor_iff (by positivity : 0 ≤ s.X*exp (cap s l))).mpr ?_⟩
    rw [← log_le_log_iff (ppos p) (by positivity : 0 < s.X*exp (cap s l)),
      log_mul xp.ne' (exp_pos _).ne',log_exp,cap,right]
    linarith only [a]
  have eq (p : Nat.Primes) : turn p * phi s.core l r (log (p.val/s.X)) = F p.val := by
    unfold F
    by_cases z : phi s.core l r (log (p.val/s.X)) = 0
    · rw [z,mul_zero,mul_zero]
    rw [prime_identity p (active_prime s inside p z),primeRow,ite_eq_left p.property,mul_div_assoc]
  rw [prime_mass]
  apply congrArg (fun x => x - (r-l)*s.core.logLength)
  calc
    _ = ∑ p ∈ U, F p.val := sum_congr rfl fun _ _ => eq _
    _ = ∑ n ∈ U.image (fun p => p.val), F n := by
      symm
      apply sum_image
      intro p _ q _ h
      exact Subtype.ext h
    _ = ∑ n ∈ Finset.Icc 1 (endN s l), F n := by
      apply sum_subset cmp
      intro n hn h
      unfold F primeRow
      by_cases prime : n.Prime
      · have z : phi s.core l r (log (n/s.X)) = 0 := by
          apply support s l r
          intro hs
          apply h
          refine mem_image.mpr ⟨⟨n,prime⟩,mem_upTo.mpr ?_,rfl⟩
          have a := hs.2
          have np : 0 < (n:ℝ) := by exact_mod_cast prime.pos
          rw [right,log_div np.ne' xp.ne'] at a
          change log (n:ℝ) ≤ log s.b - (l-log s.X)
          linarith only [a]
        rw [z,mul_zero]
      rw [ite_eq_right prime,zero_div,zero_mul]

theorem exact_gap (lr : l ≤ r) (inside : Set.Ioc l r ⊆ logs s.H) :
    -(∫ y, pair s l r coeff y) - discrepancy s l r =
      ∑ n ∈ Finset.Icc 1 (endN s l),
        (coeff n - primeRow n)/n * phi s.core l r (log (n/s.X)) := by
  rw [PrimeOrb.Overlap25.partial_sum s lr,prime_test s inside,sub_sub_sub_cancel_right]
  unfold sumTest
  rw [← sum_sub_distrib]
  exact sum_congr rfl fun _ _ => by rw [sub_div,sub_mul]

/-- One absolute constant works for all regular scales and intervals.
Here the arithmetic row is defined directly on rational prime powers. -/
theorem comparison :
    ∃ K : ℝ, 0 < K ∧ ∀ {q : ℕ} {P : ScaleParams} (s : Scale q P) {l r : ℝ},
    l ≤ r → Set.Ioc l r ⊆ logs s.H →
      discrepancy s l r ≤ -(∫ y, pair s l r coeff y) ∧
      -(∫ y, pair s l r coeff y) - discrepancy s l r ≤ K*(r-l)/√(low s r) ∧
      (∫ y, |deriv (phi s.core l r) y - phi s.core l r y|) ≤
        (2+(r-l))*s.core.logLength := by
  obtain ⟨C,hC,hT⟩ := tail_bound
  refine ⟨3*C,by positivity,?_⟩
  intro q P s l r lr inside
  refine ⟨sub_nonneg.mp ?_,?_,variation s.core lr⟩
  · rw [exact_gap s lr inside]
    apply sum_nonneg
    intro n _
    exact mul_nonneg (div_nonneg (loss_bound n).1 (Nat.cast_nonneg _)) (nonneg s.core l r _)
  rw [exact_gap s lr inside]
  let S := Finset.Icc 1 (endN s l)
  let T := S.filter fun n : ℕ => low s r ≤ (n:ℝ)
  let f := fun n : ℕ => (coeff n - primeRow n)/n * phi s.core l r (log (n/s.X))
  have cut : (∑ n ∈ S, f n) = ∑ n ∈ T, f n := by
    symm
    apply sum_subset (filter_subset _ _)
    intro n hn h
    have z : phi s.core l r (log (n/s.X)) = 0 := by
      by_contra hz
      exact h (mem_filter.mpr ⟨hn,lower_cut s l r (mem_Icc.mp hn).1 hz⟩)
    simp [f,z]
  have p := sub_nonneg.mpr lr
  have a := hT (low s r) (low_pos s r) T (fun _ hn => (mem_filter.mp hn).2)
  calc
    _ = ∑ n ∈ T, f n := cut
    _ ≤ ∑ n ∈ T, 3*(r-l) * (loss n/n) := by
      apply sum_le_sum
      intro n hn
      refine (mul_le_mul (div_le_div_of_nonneg_right (loss_bound n).2
        (Nat.cast_nonneg _)) (upper s.core lr (log (n/s.X))) (nonneg s.core l r _)
        (div_nonneg (mul_nonneg (by norm_num) (loss_nonneg n)) (Nat.cast_nonneg _))).trans_eq ?_
      ring
    _ ≤ _ := by
      rw [← mul_sum]
      exact (mul_le_mul_of_nonneg_left a (by positivity : 0 ≤ 3*(r-l))).trans_eq (by ring)

#print axioms active_prime
#print axioms prime_test
#print axioms exact_gap
#print axioms comparison

/-- The lower edge of the support gives a factor b^49 after a square root. -/
theorem scale_cut (lr : l < r) (inside : Set.Ioc l r ⊆ logs s.H) :
    (s.m:ℝ) * s.b^49 ≤ √(low s r) := by
  have hr : exp r ≤ s.b :=
    (s.regH.subset (inside (show r ∈ Set.Ioc l r from ⟨lr,le_rfl⟩))).2
  have bp : 0 < (s.b:ℝ) := by exact_mod_cast s.b_pos
  have b := s.b_pos
  have m := s.m_pos
  apply Real.le_sqrt_of_sq_le
  rw [low,exp_neg,← div_eq_mul_inv,le_div_iff₀ bp,le_div_iff₀ (exp_pos _),s.X_eq]
  refine (mul_le_mul_of_nonneg_left hr
    (by positivity : 0 ≤ ((s.m:ℝ) * s.b^49)^2*s.b)).trans_eq ?_
  ring

/-- Uniform absolute and relative losses. The width can shrink independently
of all other parameters. -/
theorem uniform_comparison :
    ∃ K : ℝ, 0 < K ∧ ∀ {q : ℕ} {P : ScaleParams} (s : Scale q P) {l r : ℝ},
    l < r → Set.Ioc l r ⊆ logs s.H →
      0 ≤ -(∫ y, pair s l r coeff y) - discrepancy s l r ∧
      -(∫ y, pair s l r coeff y) - discrepancy s l r ≤ K*(r-l)/(s.m*(s.b:ℝ)^49) ∧
      -(∫ y, pair s l r coeff y) - discrepancy s l r ≤
        (K/(6*(s.b:ℝ)^50))*allowance s l r := by
  obtain ⟨K,hK,h⟩ := comparison
  refine ⟨K,hK,?_⟩
  intro q P s l r lr inside
  obtain ⟨a,c,_⟩ := h s lr.le inside
  have p := sub_pos.mpr lr
  have bp := s.b_pos
  have mp := s.m_pos
  have u := c.trans (div_le_div_of_nonneg_left (by positivity) (by positivity)
    (scale_cut s lr inside))
  refine ⟨sub_nonneg.mpr a,u,u.trans ?_⟩
  have le : 6*(r-l)*s.b/s.m ≤ allowance s l r := by
    unfold PrimeOrb.TurnRays.allowance
    rw [show 6*(r-l)*s.b/s.m = (r-l)*(6*(s.b:ℝ)/s.m) by ring]
    exact mul_le_mul_of_nonneg_left (by linarith only [core_le s]) p.le
  refine (le_of_eq ?_).trans (mul_le_mul_of_nonneg_left le
    (by positivity : 0 ≤ K/(6*(s.b:ℝ)^50)))
  field_simp

#print axioms scale_cut
#print axioms uniform_comparison

/-- Only the values of the summatory remainder on the support of the kernel
are needed for a fixed-interval estimate. -/
theorem fixed_estimate (lr : l ≤ r) (inside : Set.Ioc l r ⊆ logs s.H)
    {u : ℝ} (hu : 0 ≤ u)
    (bound : ∀ y ∈ Set.Icc (left s r) (right s l),
      |remainder coeff (s.X*exp y) / (s.X*exp y)| ≤ u) :
    discrepancy s l r ≤ u * ((2+(r-l))*s.core.logLength) := by
  obtain ⟨_,_,h⟩ := comparison
  apply (h s lr inside).1.trans
  calc
    _ ≤ ∫ y, u * |kernel s.core l r y| := by
      rw [← integral_neg]
      apply integral_mono_ae (pair_int s lr coeff).neg ((kernel_int s.core lr).abs.const_mul u)
      filter_upwards [deriv_ae s.core lr] with y hy
      change -pair s l r coeff y ≤ u * |kernel s.core l r y|
      by_cases mem : y ∈ Set.Icc (left s r) (right s l)
      · apply (neg_le_abs _).trans
        rw [pair,abs_mul]
        exact mul_le_mul_of_nonneg_right (bound y mem) (abs_nonneg _)
      have z : kernel s.core l r y = 0 := by
        rw [kernel,hy,edge_support s l r lr mem,support s l r mem,sub_zero]
      simp only [pair,z,mul_zero,neg_zero,abs_zero,le_refl]
    _ ≤ _ := by
      rw [integral_const_mul]
      exact mul_le_mul_of_nonneg_left (variation s.core lr) hu

theorem fixed_dip (lr : l < r) (inside : Set.Ioc l r ⊆ logs s.H)
    {u : ℝ} (hu : 0 ≤ u)
    (bound : ∀ y ∈ Set.Icc (left s r) (right s l),
      |remainder coeff (s.X*exp y) / (s.X*exp y)| ≤ u)
    (small : u*((2+(r-l))*s.core.logLength) < allowance s l r) :
    ∃ y ∈ Set.Ioo l r, Paper.turnMass s (exp y) < log q + 6*(s.b:ℝ)/s.m :=
  signed_dip s lr inside ((fixed_estimate s lr.le inside hu bound).trans_lt small)

#print axioms fixed_estimate
#print axioms fixed_dip
end PrimeOrb.Overlap25
end

