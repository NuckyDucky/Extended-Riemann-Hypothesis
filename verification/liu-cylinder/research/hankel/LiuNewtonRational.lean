import LiuNewtonTail
import LiuNewtonShell

/-! The remaining terms are positive weights on rational primes.
Their sum differs from the full moment by an explicitly summable tail. -/
noncomputable section
namespace FieldTarget.Newton
open Real Filter Topology NumberField DedekindZetaZeroFree.Odlyzko
open scoped Classical

def atom (a : ℝ) (n : ℕ) (p : Nat.Primes) :=
  logp p * exp (-a * logp p) * (logp p ^ n / n.factorial)

theorem atom_nonneg (a : ℝ) (n : ℕ) (p : Nat.Primes) : 0 ≤ atom a n p := by
  have h := logp_pos p
  unfold atom
  positivity

variable (K : Type) [Field K] [NumberField K]

def primeEntry (B : ℕ) (a : ℝ) (n : ℕ) (p : Nat.Primes) :=
  if B < p.val then (singles K p:ℝ) * atom a n p else 0

def omitted (B : ℕ) (a : ℝ) := moment (tailMass K B a) (siteRate K)

theorem prime_nonneg (B : ℕ) (a : ℝ) (n : ℕ) (p : Nat.Primes) :
    0 ≤ primeEntry K B a n p := by
  unfold primeEntry
  split
  · exact mul_nonneg (Nat.cast_nonneg _) (atom_nonneg _ _ _)
  · exact le_rfl

theorem omitted_nonneg (B : ℕ) (a : ℝ) (n : ℕ) : 0 ≤ omitted K B a n :=
  tsum_nonneg (entry_pos (tail_nonneg K B a) (site_nonneg K) n)

theorem omitted_small (B : ℕ) {a R : ℝ} (hR : 0 < R) (he : 1/2 < a-R) :
    Tendsto (fun n => R^(n+1) * omitted K B a n) atTop (𝓝 0) := by
  have h := (double_sum (tail_nonneg K B a) (site_nonneg K) hR.le
    (tail_tilt K B he)).prod_symm.prod
  have ht := h.tendsto_atTop_zero.const_mul R
  rw [mul_zero] at ht
  refine ht.congr' (.of_forall fun n => ?_)
  change R * (∑' v, entry (tailMass K B a) (siteRate K) n v * R^n) =
    R^(n+1) * (∑' v, entry (tailMass K B a) (siteRate K) n v)
  rw [tsum_mul_right]
  ring

theorem first_power (B : ℕ) (a : ℝ) (n : ℕ) (x : Fiber K) :
    HasSum (fun k => entry (mass K a) (rate K) n (sitesEquiv K (x,k)) -
      entry (tailMass K B a) (siteRate K) n (x,k))
      (if B < x.1.val ∧ degree K x = 1 then atom a n x.1 else 0) := by
  refine (hasSum_ite_eq (0:ℕ) _).congr_fun fun k => ?_
  by_cases h : k = 0
  · subst k
    by_cases hx : B < x.1.val ∧ degree K x = 1
    · have hv : retained K B (x,0) := ⟨hx.1,hx.2,rfl⟩
      simp only [entry,tailMass,ite_eq_left hv,ite_eq_left hx,ite_true,zero_mul,sub_zero]
      have ht : rate K (sitesEquiv K (x,0)) = logp x.1 := by
        change (((0:ℕ):ℝ)+1)*Real.log (primeIdealNorm K (rationalPrimeFiberEquiv K x)) = _
        rw [site_norm,hx.2]
        norm_num
      have hm : mass K a (sitesEquiv K (x,0)) = logp x.1 * exp (-a * logp x.1) := by
        rw [mass,ht]
        change Real.log (primeIdealNorm K (rationalPrimeFiberEquiv K x)) * _ = _
        rw [site_norm,hx.2]
        norm_num
      rw [hm,ht,atom]
    · have hv : ¬retained K B (x,0) := fun h => hx ⟨h.1,h.2.1⟩
      simp [entry,tailMass,siteRate,hv,hx]
  · have hv : ¬retained K B (x,k) := fun h' => h h'.2.2
    simp [entry,tailMass,siteRate,hv,h]

theorem rational_sum (B : ℕ) {a : ℝ} (ha : 1 < a) (n : ℕ) :
    HasSum (primeEntry K B a n) (b K a n - omitted K B a n) := by
  have ht : HasSum (entry (tailMass K B a) (siteRate K) n) (omitted K B a n) :=
    (summable_entry (tail_nonneg K B a) (site_nonneg K) (t:=(a-1)/2)
      (by linarith) (tail_tilt K B (by linarith)) n).hasSum
  have hs : HasSum (fun v : Sites K => entry (mass K a) (rate K) n (sitesEquiv K v))
      (b K a n) := (sitesEquiv K).hasSum_iff.mpr (prime_moment K ha n)
  have hr := (hs.sub ht).prod_fiberwise (g:=fun x : Fiber K =>
    if B < x.1.val ∧ degree K x = 1 then atom a n x.1 else 0) (first_power K B a n)
  refine hr.sigma fun p => ?_
  convert (hasSum_fintype (fun c : RationalPrimeFiber K p =>
    if B < p.val ∧ degree K ⟨p,c⟩ = 1 then atom a n p else 0)) using 1
  rw [primeEntry,singles,Nat.cast_sum,Finset.sum_mul]
  by_cases hp : B < p.val
  · simp [hp]
  · simp [hp]

theorem scaled_error {F : ℂ → ℂ} {a R : ℝ} {q : ℕ → ℝ}
    (hF : Differentiable ℂ F) (hs : Expansion F a q) (hR : 0 < R)
    (hn : ∀ s ∈ Metric.closedBall (a:ℂ) R, F s ≠ 0) :
    Tendsto (fun n => R^(n+1) * q n) atTop (𝓝 0) := by
  have h := NewtonReview.blank_shell (q:=fun n => (q n:ℂ)) hF hR hn hs
  simpa only [Function.comp_def,← Complex.ofReal_pow,← Complex.ofReal_mul,Complex.ofReal_re,
    Complex.zero_re] using (Complex.continuous_re.tendsto _).comp h

end FieldTarget.Newton
end
#print axioms FieldTarget.Newton.rational_sum
#print axioms FieldTarget.Newton.omitted_small
