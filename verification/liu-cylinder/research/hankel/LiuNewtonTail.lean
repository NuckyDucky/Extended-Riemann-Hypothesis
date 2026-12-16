import LiuNewtonFibers
import LiuAveragePowers

/-! Remove all higher powers, all higher residue degrees, and any
prescribed finite initial segment. Their tilted mass is summable strictly
to the right of 1/2. This uses the rational series from LiuAverage. -/
noncomputable section
namespace FieldTarget.Newton
open Real Filter NumberField IsDedekindDomain DedekindZetaZeroFree.Odlyzko
open scoped Classical
open LiuAverage
open ArithmeticFunction hiding log

def logp (p : Nat.Primes) := Real.log (p.val:ℝ)

theorem logp_two (p : Nat.Primes) : Real.log 2 ≤ logp p :=
  Real.log_le_log (by norm_num) (by exact_mod_cast p.property.two_le)

theorem logp_pos (p : Nat.Primes) : 0 ≤ logp p :=
  (Real.log_nonneg (by norm_num)).trans (logp_two p)

def start (B : ℕ) (p : Nat.Primes) : ℕ := if B < p.val then 2 else 1

def initial (B : ℕ) (σ : ℝ) (p : Nat.Primes) :=
  logp p * Real.exp (-σ * ((start B p:ℝ)*logp p))

theorem initial_sum (B : ℕ) {σ : ℝ} (hσ : 1/2 < σ) : Summable (initial B σ) := by
  have hs := (rational_summable (by linarith : 0 < 2*σ - 1)).comp_injective
    Nat.Primes.coe_nat_injective
  apply hs.congr_cofinite
  have ht : Tendsto (fun p : Nat.Primes => p.val) cofinite atTop := by
    rw [← Nat.cofinite_eq_atTop]
    exact Nat.Primes.coe_nat_injective.tendsto_cofinite
  filter_upwards [ht.eventually (eventually_gt_atTop B)] with p hp
  change B < p.val at hp
  simp only [Function.comp_apply,initial,start,ite_eq_left hp,logp,
    line_rational p.property.pos,vonMangoldt_apply_prime p.property]
  push_cast
  ring_nf

variable (K : Type) [Field K] [NumberField K]

abbrev Sites := Fiber K × ℕ

def sitesEquiv : Sites K ≃ Powers K :=
  Equiv.prodCongr (rationalPrimeFiberEquiv K) (Equiv.refl _)

def retained (B : ℕ) (v : Sites K) : Prop :=
  B < v.1.1.val ∧ degree K v.1 = 1 ∧ v.2 = 0

def tailMass (B : ℕ) (a : ℝ) (v : Sites K) :=
  if retained K B v then 0 else mass K a (sitesEquiv K v)

def siteRate (v : Sites K) := rate K (sitesEquiv K v)

theorem site_nonneg (v : Sites K) : 0 ≤ siteRate K v := rate_pos K _

theorem tail_nonneg (B : ℕ) (a : ℝ) (v : Sites K) : 0 ≤ tailMass K B a v := by
  unfold tailMass
  split
  · exact le_rfl
  · exact mass_pos K a _

theorem site_norm (x : Fiber K) :
    Real.log (primeIdealNorm K (rationalPrimeFiberEquiv K x)) =
      (degree K x:ℝ) * logp x.1 := by
  rw [norm_degree,Nat.cast_pow,Real.log_pow]
  rfl

theorem initial_fiber (B : ℕ) {σ : ℝ} (hσ : 1/2 < σ) :
    Summable (fun x : Fiber K => (degree K x:ℝ) * initial B σ x.1) := by
  have hi (p : Nat.Primes) : 0 ≤ initial B σ p := mul_nonneg (logp_pos _) (exp_pos _).le
  refine (summable_sigma_of_nonneg (fun x : Fiber K => mul_nonneg
    (Nat.cast_nonneg (degree K x)) (hi x.1))).mpr ⟨fun _ => (hasSum_fintype _).summable,?_⟩
  simp only [tsum_fintype,← Finset.sum_mul]
  exact Summable.of_nonneg_of_le (fun p => mul_nonneg
    (Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _) (hi p)) (fun p =>
    mul_le_mul_of_nonneg_right (sum_degrees_le K p) (hi p))
    ((initial_sum B hσ).mul_left (Module.finrank ℚ K:ℝ))

theorem tail_exponent (B : ℕ) (v : Sites K) (h : ¬ retained K B v) :
    start B v.1.1 + (v.2 - 1) ≤ (v.2+1)*degree K v.1 := by
  have hf := degree_pos K v.1
  have hh := Nat.le_mul_of_pos_right (v.2+1) hf
  unfold retained at h
  unfold start
  by_cases h0 : v.2 = 0
  · rw [h0,zero_add,one_mul]
    split <;> omega
  · split <;> omega

def ratio2 (σ : ℝ) := exp (-σ * Real.log 2)

theorem tail_majorant (B : ℕ) {σ : ℝ} (hσ : 1/2 < σ) (v : Sites K) :
    tailMass K B σ v ≤ (degree K v.1:ℝ) * initial B σ v.1.1 * ratio2 σ ^ (v.2-1) := by
  have h0 := logp_pos v.1.1
  have h1 : 0 < σ := by linarith
  unfold tailMass
  split_ifs with h
  · unfold initial ratio2
    positivity
  have ht : (start B v.1.1:ℝ) + ((v.2-1:ℕ):ℝ) ≤ ((v.2:ℝ)+1) * degree K v.1 := by
    exact_mod_cast tail_exponent K B v h
  have he := add_le_add_right (mul_le_mul_of_nonneg_left (logp_two v.1.1)
    (Nat.cast_nonneg (v.2-1))) ((start B v.1.1:ℝ) * logp v.1.1)
  have he' := mul_le_mul_of_nonneg_right ht h0
  change Real.log (primeIdealNorm K (rationalPrimeFiberEquiv K v.1)) * exp
    (-σ * (((v.2:ℝ)+1)*Real.log (primeIdealNorm K (rationalPrimeFiberEquiv K v.1)))) ≤ _
  rw [site_norm,initial,ratio2,← exp_natCast_mul,← mul_assoc (degree K v.1:ℝ) (logp _) (exp _),mul_assoc _ (exp _),← exp_add]
  apply mul_le_mul_of_nonneg_left _ (mul_nonneg (Nat.cast_nonneg _) h0)
  apply exp_monotone
  have hb := mul_le_mul_of_nonpos_left
    (show (start B v.1.1:ℝ)*logp v.1.1 + ((v.2-1:ℕ):ℝ)*Real.log 2 ≤
      ((v.2:ℝ)+1)*degree K v.1 * logp v.1.1 by linarith only [he,he'])
    (neg_nonpos.mpr h1.le)
  linarith only [hb]

theorem tail_sum (B : ℕ) {σ : ℝ} (hσ : 1/2 < σ) : Summable (tailMass K B σ) := by
  have hq : 0 < ratio2 σ := exp_pos _
  have hq' : ratio2 σ < 1 := exp_lt_one_iff.mpr
    (mul_neg_of_neg_of_pos (by linarith) (Real.log_pos (by norm_num)))
  have ht : Summable (fun n : ℕ => ratio2 σ ^ (n-1)) := by
    apply (summable_nat_add_iff 1).mp
    simpa only [Nat.add_sub_cancel] using summable_geometric_of_lt_one hq.le hq'
  have hp := (initial_fiber K B hσ).mul_of_nonneg ht (fun x =>
    mul_nonneg (Nat.cast_nonneg _) (mul_nonneg (logp_pos _) (exp_pos _).le))
    (fun n => pow_nonneg hq.le _)
  exact Summable.of_nonneg_of_le (tail_nonneg K B σ) (tail_majorant K B hσ) hp

theorem tail_tilt (B : ℕ) {a R : ℝ} (h : 1/2 < a-R) :
    Summable (fun v => tailMass K B a v * exp (R * siteRate K v)) := by
  refine (tail_sum K B h).congr fun v => ?_
  unfold tailMass
  split
  · rw [zero_mul]
  · rw [mass,mass,mul_assoc,← exp_add,siteRate]
    ring_nf

end FieldTarget.Newton
end
#print axioms FieldTarget.Newton.tail_tilt
