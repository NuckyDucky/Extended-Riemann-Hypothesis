import LiuAverage

/-! One contrast before smoothing, even without splitting a window into bands. -/
noncomputable section
namespace FieldTarget.LogContrast
open Finset Real LiuAverage

variable (S : Finset Nat.Primes)
def ink (m : ℕ) := ∑ q ∈ S, log q.val * m.factorization q.val
def delta (n : ℕ) :=
  row dottieHeight S (fun q => log q.val) (n+1) -
  row dottieHeight S (fun q => log q.val) n

theorem ink_mul {m n : ℕ} (hm : m ≠ 0) (hn : n ≠ 0) :
    ink S (m*n) = ink S m + ink S n := by
  simp only [ink,Nat.factorization_mul hm hn,add_apply,Nat.cast_add,mul_add,sum_add_distrib]

theorem ink_prime (p : Nat.Primes) :
    ink S p.val = if p ∈ S then log p.val else 0 := by
  unfold ink
  by_cases hp : p ∈ S
  · rw [ite_eq_left hp,sum_eq_single_of_mem p hp]
    · simp [p.property.factorization_self]
    · intro q _ hq
      have he : p.val ≠ q.val := fun h => hq (Subtype.ext h.symm)
      simp [p.property.factorization,he]
  · rw [ite_eq_right hp]
    apply sum_eq_zero
    intro q hq
    have he : p.val ≠ q.val := fun h => hp ((Subtype.ext h : p = q).symm ▸ hq)
    simp [p.property.factorization,he]

theorem ink_bounds (m : ℕ) : 0 ≤ ink S m ∧ ink S m ≤ log m := by
  let f (q : ℕ) := (m.factorization q : ℝ) * log q
  have hpos (q : ℕ) : 0 ≤ f q := by
    by_cases h : q = 0
    · simp [f,h]
    · exact mul_nonneg (by positivity)
        (log_nonneg (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr h))
  have hs : ink S m = ∑ q ∈ S.image (fun q => q.val), f q := by
    rw [sum_image (s:=S) (f:=f) (g:=fun q : Nat.Primes => q.val)
      (fun a _ b _ h => Subtype.ext h)]
    exact sum_congr rfl (fun i _ => mul_comm _ _)
  rw [hs,log_nat_eq_sum_factorization,Finsupp.sum]
  refine ⟨sum_nonneg (fun i _ => hpos i), ?_⟩
  let D := S.image (fun q => q.val) ∪ m.factorization.support
  calc
    _ ≤ ∑ q ∈ D, f q :=
      sum_le_sum_of_subset_of_nonneg subset_union_left (fun i _ _ => hpos i)
    _ = ∑ q ∈ m.factorization.support, f q := by
      symm
      apply sum_subset subset_union_right
      intro q _ h
      simp [f,Finsupp.notMem_support_iff.mp h]

variable {p : Nat.Primes} {n : ℕ}

/-- The correction involves only the labels contributing to n+1. -/
theorem contrast (ho : ∀ q ∈ S, q.val ≠ 2) (hp : p.val = 2*n+1) :
    delta S n + ink S (n+1) = if p ∈ S then log p.val else 0 := by
  have h := congrArg (ink S) (Nat.succ_mul_centralBinom_succ n)
  rw [← hp, ink_mul S (Nat.succ_ne_zero _) (Nat.centralBinom_pos _).ne',
    ink_mul S (mul_ne_zero (by decide) p.property.ne_zero) (Nat.centralBinom_pos _).ne',
    ink_mul S (by decide) p.property.ne_zero, ink_prime S p] at h
  have ht : ink S 2 = 0 := by
    let t : Nat.Primes := ⟨2, Nat.prime_two⟩
    exact (ink_prime S t).trans (ite_eq_right fun h => ho t h rfl)
  rw [ht] at h
  have hd : delta S n = ink S (n+1).centralBinom - ink S n.centralBinom := by
    simp only [delta,row,decode_eq dottie_pos.ne',ink]
  rw [hd]
  linarith

/-- A uniform absolute gap, with neither a band-width nor a size condition. -/
theorem gap (ho : ∀ q ∈ S, q.val ≠ 2) (hp : p.val = 2*n+1) :
    (p ∈ S → log (5/3) ≤ delta S n) ∧ (p ∉ S → delta S n ≤ 0) := by
  have h := contrast S ho hp
  have hb := ink_bounds S (n+1)
  constructor
  · intro hmem
    rw [ite_eq_left hmem] at h
    have hn : 1 ≤ n := by have := p.property.two_le; omega
    by_cases he : n = 1
    · subst n
      let t : Nat.Primes := ⟨2, Nat.prime_two⟩
      have htwo : ink S 2 = 0 := (ink_prime S t).trans (ite_eq_right fun h => ho t h rfl)
      change delta S 1 + ink S 2 = _ at h
      rw [htwo,hp] at h
      have hl := log_le_log (show (0:ℝ) < 5/3 by norm_num) (show (5:ℝ)/3 ≤ 3 by norm_num)
      push_cast at h
      linarith
    have ht : (5/3:ℝ)*(↑(n+1 : ℕ):ℝ) ≤ p.val := by
      rw [hp]
      push_cast
      linarith [show (2:ℝ) ≤ n by exact_mod_cast (show 2 ≤ n by omega)]
    have hv := log_le_log (by positivity) ht
    rw [log_mul (by norm_num) (by positivity)] at hv
    linarith
  · intro hmem
    rw [ite_eq_right hmem] at h
    linarith

theorem stable (ho : ∀ q ∈ S, q.val ≠ 2) (hp : p.val = 2*n+1)
    {y : ℝ} (hy : |y-delta S n| < log (5/3)/2) :
    p ∈ S ↔ log (5/3)/2 < y := by
  have h := gap S ho hp
  rw [abs_lt] at hy
  constructor
  · intro hmem
    linarith [h.1 hmem]
  · intro hl
    by_contra hn
    linarith [h.2 hn]


/-- A bounded observable formed directly from the two adjacent outputs.
Its decision threshold and error tolerance are independent of p. -/
def bounded (n : ℕ) := (exp (delta S n) - 1) / (exp (delta S n) + 1)

theorem bounded_range (n : ℕ) : -1 < bounded S n ∧ bounded S n < 1 := by
  have he := exp_pos (delta S n)
  unfold bounded
  rw [lt_div_iff₀ (by positivity),div_lt_iff₀ (by positivity)]
  constructor <;> linarith

theorem bounded_gap (ho : ∀ q ∈ S, q.val ≠ 2) (hp : p.val = 2*n+1) :
    (p ∈ S → 1/4 ≤ bounded S n) ∧ (p ∉ S → bounded S n ≤ 0) := by
  have he := exp_pos (delta S n)
  have h := gap S ho hp
  unfold bounded
  constructor
  · intro hmem
    have ha := exp_monotone (h.1 hmem)
    rw [exp_log (by norm_num)] at ha
    rw [le_div_iff₀ (by positivity)]
    linarith
  · intro hmem
    have ha := exp_le_one_iff.mpr (h.2 hmem)
    rw [div_le_iff₀ (by positivity)]
    linarith

theorem stable_bounded (ho : ∀ q ∈ S, q.val ≠ 2) (hp : p.val = 2*n+1)
    {y : ℝ} (hy : |y-bounded S n| < 1/8) :
    p ∈ S ↔ 1/8 < y := by
  have h := bounded_gap S ho hp
  rw [abs_lt] at hy
  constructor
  · intro hmem
    linarith [h.1 hmem]
  · intro hl
    by_contra hn
    linarith [h.2 hn]

theorem sharp {q : Nat.Primes} (hq : q.val = 3) (hp : p.val = 5)
    (ho : ∀ r ∈ S, r.val ≠ 2) (hqS : q ∈ S) (hpS : p ∈ S) :
    bounded S 2 = 1/4 := by
  have h := contrast S ho (show p.val = 2*2+1 by omega)
  rw [ite_eq_left hpS,hp,show 2+1 = q.val by omega,ink_prime,ite_eq_left hqS,hq] at h
  have hh : delta S 2 = log (5/3) := by
    rw [log_div (by norm_num) (by norm_num)]
    push_cast at h
    linarith
  rw [bounded,hh,exp_log (by norm_num)]
  norm_num

end FieldTarget.LogContrast
#print axioms FieldTarget.LogContrast.contrast
#print axioms FieldTarget.LogContrast.stable
#print axioms FieldTarget.LogContrast.stable_bounded
#print axioms FieldTarget.LogContrast.sharp
