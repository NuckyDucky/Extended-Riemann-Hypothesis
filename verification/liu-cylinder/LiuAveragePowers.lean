import LiuAverageField
import Mathlib.Data.Nat.Factorization.PrimePow

/-! All modifications at higher prime powers of size O(Λ(n)/n)
are analytic strictly to the right of displacement −1/2. This preserves
the rectangle test for the actual cylinder coefficients. -/
noncomputable section
namespace FieldTarget.LiuAverage
open Filter Real
open ArithmeticFunction hiding log
open scoped Classical

def highPower (q : Nat.Primes × ℕ) : ℕ := q.1.val ^ (q.2+2)

theorem highPower_injective : Function.Injective highPower := by
  rintro ⟨p,i⟩ ⟨q,j⟩ h
  have he : Nat.Primes.prodNatEquiv (p,i+1) = Nat.Primes.prodNatEquiv (q,j+1) := by
    rw [Nat.Primes.prodNatEquiv_apply,Nat.Primes.prodNatEquiv_apply]
    exact Subtype.ext h
  have h' := Nat.Primes.prodNatEquiv.injective he
  simpa using h'

theorem line_rational {n : ℕ} (hn : 0 < n) (a : ℝ) :
    lineMass rational a n = vonMangoldt n * exp (-(1+a)*log n) := by
  rw [lineMass,abs_of_nonneg (rational_nonneg _),rational,
    show -(1+a)*log n = -log n + -a*log n by ring,exp_add,exp_neg,
    exp_log (by exact_mod_cast hn : (0:ℝ) < n),div_eq_mul_inv,mul_assoc]

theorem highPower_eq (p : Nat.Primes) (k : ℕ) (y : ℝ) :
    lineMass rational y (highPower (p,k)) =
      lineMass rational (1+2*y) p.val * exp (-(1+y)*log p.val)^k := by
  change lineMass rational y (p.val^(k+2)) = _
  rw [line_rational (pow_pos p.property.pos _),line_rational p.property.pos,
    vonMangoldt_apply_pow (by omega : k+2 ≠ 0),Nat.cast_pow,log_pow,
    ← exp_nat_mul,mul_assoc,← exp_add]
  push_cast
  congr 2
  ring

theorem nonprime_summable {y : ℝ} (hy : -1/2 < y) :
    Summable (fun m : ℕ => if m.Prime then 0 else lineMass rational y m) := by
  let f (m : ℕ) := if m.Prime then 0 else lineMass rational y m
  have hzero (m : ℕ) (hm : m ∉ Set.range highPower) : f m = 0 := by
    by_cases hp : m.Prime
    · simp [f,hp]
    have h : ¬ IsPrimePow m := by
      intro h
      obtain ⟨p,k,hp',hk,rfl⟩ := (isPrimePow_nat_iff _).mp h
      have hk' : k ≠ 1 := by intro h1; apply hp; simpa [h1] using hp'
      exact hm ⟨(⟨p,hp'⟩,k-2),by change p^(k-2+2) = p^k; congr 1; omega⟩
    simp [f,lineMass,rational,vonMangoldt_eq_zero_iff.mpr h]
  let q := exp (-(1+y)*log 2)
  have hq : 0 < q := exp_pos _
  have hq' : q < 1 := exp_lt_one_iff.mpr
    (mul_neg_of_neg_of_pos (by linarith) (log_pos (by norm_num)))
  have hs : Summable (fun p : Nat.Primes => lineMass rational (1+2*y) p.val) :=
    (rational_summable (by linarith : 0 < 1+2*y)).comp_injective Nat.Primes.coe_nat_injective
  have ht := summable_geometric_of_lt_one hq.le hq'
  have hprod : Summable (fun t : Nat.Primes × ℕ =>
      lineMass rational (1+2*y) t.1.val * q^t.2) := by
    refine (summable_prod_of_nonneg (fun t => by unfold lineMass; positivity)).mpr ?_
    refine ⟨fun p => ht.mul_left (lineMass rational (1+2*y) p.val),?_⟩
    simp_rw [tsum_mul_left]
    exact hs.mul_right _
  apply (highPower_injective.summable_iff hzero).mp
  apply Summable.of_nonneg_of_le _ _ hprod
  · intro t
    simp only [Function.comp_apply,f]
    split
    · exact le_rfl
    · unfold lineMass
      positivity
  · rintro ⟨p,k⟩
    simp only [Function.comp_apply,f]
    rw [ite_eq_right (show ¬(highPower (p,k)).Prime from Nat.Prime.not_prime_pow (by
      change 2 ≤ k+2; omega)),highPower_eq]
    apply mul_le_mul_of_nonneg_left _ (by unfold lineMass; positivity)
    exact pow_le_pow_left₀ (exp_pos _).le
      (exp_monotone (mul_le_mul_of_nonpos_left (log_le_log (by norm_num)
        (show (2:ℝ) ≤ p.val by exact_mod_cast p.property.two_le)) (by linarith))) k

theorem series_term {c : ℕ → ℝ} (h0 : c 0 = 0) (z : ℂ) (m : ℕ) :
    summand c z m = LSeries.term (fun n => (c n:ℂ)) z m := by
  by_cases hm : m = 0
  · simp [hm,h0,summand]
  have hn : (m:ℂ) ≠ 0 := by exact_mod_cast hm
  rw [summand,LSeries.term_of_ne_zero hm,Complex.ofReal_log (Nat.cast_nonneg _),
    Complex.ofReal_natCast,Complex.cpow_def_of_ne_zero hn,neg_mul,mul_comm z,
    Complex.exp_neg,div_eq_mul_inv]

theorem difference_series {c d : ℕ → ℝ} (h0 : c 0 = d 0) {a t : ℝ}
    (hc : Summable (lineMass c a)) (hd : Summable (lineMass d a)) :
    regular c (point a t) - regular d (point a t) =
      LSeries (fun n => ((c n-d n:ℝ):ℂ)) (point a t) := by
  have hs {b : ℕ → ℝ} (hb : Summable (lineMass b a)) : Summable (summand b (point a t)) := by
    apply Summable.of_norm
    simpa only [norm_summand] using hb
  rw [regular,regular,sub_sub_sub_cancel_right,series,series,← (hs hc).tsum_sub (hs hd),LSeries]
  apply tsum_congr
  intro n
  rw [← series_term (c:=fun m => c m-d m) (by simp [h0])]
  simp only [summand,Complex.ofReal_sub,sub_mul]

theorem difference_analytic {c d : ℕ → ℝ} {M : ℕ}
    (hc : ∀ n, 0 ≤ c n ∧ c n ≤ 2*rational n) (hd : ∀ n, 0 ≤ d n ∧ d n ≤ 2*rational n)
    (hp : ∀ p : Nat.Primes, M < p.val → c p.val = d p.val) :
    DifferentiableOn ℂ (LSeries (fun n => ((c n-d n:ℝ):ℂ))) {z | -1/2 < z.re} := by
  let b (n : ℕ) : ℂ := ((c n-d n:ℝ):ℂ)
  have h0 : c 0-d 0 = 0 := by
    have h : rational 0 = 0 := by simp [rational]
    linarith [(hc 0).1,(hc 0).2,(hd 0).1,(hd 0).2]
  have ha : LSeries.abscissaOfAbsConv b ≤ ((-1/2:ℝ):EReal) := by
    apply LSeries.abscissaOfAbsConv_le_of_forall_lt_LSeriesSummable
    intro y hy
    apply Summable.of_norm
    let f := fun n : ℕ => if n.Prime then 0 else lineMass rational y n
    have hsum := (nonprime_summable hy).mul_left 2
    refine Summable.of_nonneg_of_le (fun n => norm_nonneg _) ?_
      (hsum.congr_atTop (g₁:=fun n => if M < n then 2*f n else ‖LSeries.term b y n‖) ?_)
    · intro n
      split
      next hn =>
        rw [← series_term (c:=fun m => c m-d m) h0]
        have hpt : (y:ℂ) = point y 0 := by simp [point]
        rw [hpt,norm_summand]
        unfold f
        split
        next h =>
          have he := hp ⟨n,h⟩ hn
          change c n = d n at he
          simp [lineMass,he]
        next =>
          rw [lineMass,lineMass,← mul_assoc,abs_of_nonneg (rational_nonneg n)]
          apply mul_le_mul_of_nonneg_right _ (exp_pos _).le
          exact abs_le.mpr ⟨by linarith [(hc n).1,(hd n).2],by linarith [(hd n).1,(hc n).2]⟩
      next => exact le_rfl
    · filter_upwards [eventually_gt_atTop M] with n hn
      exact (ite_eq_left hn).symm
  apply (LSeries_differentiableOn b).mono
  intro z hz
  exact ha.trans_lt (EReal.coe_lt_coe_iff.mpr hz)

theorem extends_of_large_primes {c d : ℕ → ℝ} {M : ℕ}
    (hc : ∀ n, 0 ≤ c n ∧ c n ≤ 2*rational n) (hd : ∀ n, 0 ≤ d n ∧ d n ≤ 2*rational n)
    (hp : ∀ p : Nat.Primes, M < p.val → c p.val = d p.val)
    {r a H : ℝ} (hr : r < 1/2) (ha : 0 < a) (he : extendsOn d r a H) :
    extendsOn c r a H := by
  obtain ⟨F,hF,he⟩ := he
  have h0 : c 0 = d 0 := by
    have h : rational 0 = 0 := by simp [rational]
    linarith [(hc 0).1,(hc 0).2,(hd 0).1,(hd 0).2]
  have hs {b : ℕ → ℝ} (h : ∀ n, 0 ≤ b n ∧ b n ≤ 2*rational n) :
      Summable (lineMass b a) := by
    apply Summable.of_nonneg_of_le (fun m => by unfold lineMass; positivity) ?_
      ((rational_summable ha).mul_left 2)
    intro m
    rw [lineMass,lineMass,abs_of_nonneg (h m).1,abs_of_nonneg (rational_nonneg m),← mul_assoc]
    exact mul_le_mul_of_nonneg_right (h m).2 (exp_pos _).le
  refine ⟨fun z => F z + LSeries (fun n => ((c n-d n:ℝ):ℂ)) z, hF.add
    ((difference_analytic hc hd hp).mono ?_),?_⟩
  · intro z hz
    show -1/2 < z.re
    linarith [show -r ≤ z.re from hz.1.1]
  · intro t ht
    dsimp only
    rw [he t ht,← difference_series h0 (hs hc) (hs hd)]
    ring

theorem extends_iff_large_primes {c d : ℕ → ℝ} {M : ℕ}
    (hc : ∀ n, 0 ≤ c n ∧ c n ≤ 2*rational n) (hd : ∀ n, 0 ≤ d n ∧ d n ≤ 2*rational n)
    (hp : ∀ p : Nat.Primes, M < p.val → c p.val = d p.val)
    {r a H : ℝ} (hr : r < 1/2) (ha : 0 < a) :
    extendsOn c r a H ↔ extendsOn d r a H :=
  ⟨extends_of_large_primes hd hc (M:=M) (fun p h => (hp p h).symm) hr ha,
    extends_of_large_primes hc hd hp hr ha⟩

end FieldTarget.LiuAverage
end
#print axioms FieldTarget.LiuAverage.nonprime_summable
#print axioms FieldTarget.LiuAverage.difference_analytic
#print axioms FieldTarget.LiuAverage.extends_iff_large_primes
