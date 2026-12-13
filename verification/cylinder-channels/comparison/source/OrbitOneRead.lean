import OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Gaussian.Kernel
import OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Scale
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import OrbitWeights
import OrbitWindow

/-!
# One Gaussian interval shared by finitely many weighted tests

The kernel identity, normalization and pointwise density bound are from OpenAI
math, Primes/Gaussian/Kernel, revision 0a7d702ba75db81ba09de7600adeefcd637588c1
(Apache-2.0). Each test costs at most two trims times its total mass.
-/
namespace FieldTarget.OrbitOneAverage
open MeasureTheory
open OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Gaussian

variable {B v δ R T : ℝ}

noncomputable abbrev cut (B δ x : ℝ) := Set.Ioc (x-B+δ) (x-δ)

theorem trim (hv : 1 ≤ v) (hδ : 0 ≤ δ) (hB : 2*δ ≤ B) (x : ℝ) :
    weight B v x ≤ (∫ y in cut B δ x, density v y) + 2*δ := by
  have hi := (continuous_density v).intervalIntegrable (μ := volume)
  have bound (s : ℝ) : (∫ y in s..s+δ, density v y) ≤ δ := by
    simpa using intervalIntegral.integral_mono_on (le_add_of_nonneg_right hδ)
      (hi s _) (intervalIntegrable_const (c := (1:ℝ))) (fun y _ => density_le_one hv y)
  have a := intervalIntegral.integral_add_adjacent_intervals (hi (x-B) (x-B+δ)) (hi _ (x-δ))
  have b := intervalIntegral.integral_add_adjacent_intervals (hi (x-B) (x-δ)) (hi _ x)
  have e := bound (x-δ)
  rw [sub_add_cancel] at e
  rw [weight_eq, cut, ← intervalIntegral.integral_of_le (by linarith : x-B+δ ≤ x-δ)]
  linarith only [a,b,e,bound (x-B)]

theorem choose {ι : Type*} (P : Finset ι) (x w : ι → ℝ)
    (hv : 1 ≤ v) (hδ : 0 ≤ δ) (hB : 2*δ ≤ B) (hT : 0 ≤ T)
    (hw : ∀ i ∈ P, 0 ≤ w i) (hR : ∀ i ∈ P, w i ≠ 0 → |x i| ≤ R)
    (he : T + (∑ i ∈ P, w i)*(2*δ) < ∑ i ∈ P, w i * weight B v (x i)) :
    ∃ y : ℝ, -R-B ≤ y ∧ y+B ≤ R+B ∧
      T < ∑ i ∈ P, if y ∈ cut B δ (x i) then w i else 0 := by
  classical
  let f (i : ι) (y : ℝ) := if y ∈ cut B δ (x i) then w i else 0
  let F (i : ι) (y : ℝ) := f i y * density v y
  have hv0 := zero_lt_one.trans_le hv
  have H := integrable_density hv0
  have eq (i : ι) : F i = (cut B δ (x i)).indicator (fun y => w i * density v y) := by
    ext y
    by_cases h : y ∈ cut B δ (x i) <;> simp only [F,f,Set.indicator,h,ite_true,ite_false,zero_mul]
  have hf (i : ι) : Integrable (F i) := by
    rw [eq]
    exact (H.const_mul _).indicator measurableSet_Ioc
  by_contra! hn
  have upper : (∫ y, ∑ i ∈ P, F i y) ≤ T := by
    have hto : (∫ y, T * density v y) = T := by rw [integral_const_mul, integral_density hv0, mul_one]
    refine le_trans (integral_mono (integrable_finsetSum _ (fun i _ => hf i))
      (H.const_mul T) ?_) hto.le
    intro y
    change ∑ i ∈ P, f i y * density v y ≤ T * density v y
    rw [← Finset.sum_mul]
    apply mul_le_mul_of_nonneg_right _ (density_nonneg _ _)
    by_cases h : -R-B ≤ y ∧ y+B ≤ R+B
    · exact hn y h.1 h.2
    refine le_trans (Finset.sum_eq_zero ?_).le hT
    intro i hi
    unfold f
    split
    · next he' =>
        by_contra hne
        have r := abs_le.mp (hR i hi hne)
        exact h (by constructor <;> linarith only [r,he'.1,he'.2,hδ])
    · rfl
  rw [integral_finsetSum _ (fun i _ => hf i)] at upper
  apply he.not_ge
  refine le_trans ?_ (add_le_add upper le_rfl)
  rw [Finset.sum_mul, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i hi => ?_
  rw [eq,integral_indicator measurableSet_Ioc,integral_const_mul,← mul_add]
  exact mul_le_mul_of_nonneg_left (trim hv hδ hB _) (hw i hi)

end FieldTarget.OrbitOneAverage

#print axioms FieldTarget.OrbitOneAverage.trim
#print axioms FieldTarget.OrbitOneAverage.choose

/-!
# A translated log interval and its buffered core
Uses OpenAI math Primes/Scale, and the exponential buffer estimate
from OrbitPair. Only one interval is needed for every translate.
-/
namespace FieldTarget.OrbitOneBand
open Real
open OAI.NumberTheory.ExtendedRiemannHypothesis.Primes

private theorem single {u v : ℝ} (h : u < v) :
    ∃ L : Band, L.card = 1 ∧ L.logLength = v-u ∧
      ∀ z : ℝ, z ∈ L.carrier ↔ exp u ≤ z ∧ z ≤ exp v := by
  let L : Band := {
    intervals := {(exp u, exp v)}
    pos := by simp [exp_pos]
    lt := by simpa using h
    separated := by simp }
  exact ⟨L,by simp [L,Band.card],by simp [L,Band.logLength],by simp [L,Band.carrier,Set.mem_Icc]⟩

theorem pair {q b : ℕ} {y δ : ℝ} (hq : 1 < (q:ℝ)) (hb : 1 < (b:ℝ))
    (hl : -log b ≤ y) (hr : y + log q ≤ log b)
    (hδ : 0 < δ) (hs : 2*δ < log q) (hbuf : 1/(b:ℝ)^100 < δ*(1/(b:ℝ)))
    (hloss : 2*δ ≤ 1/(b:ℝ)^3) :
    ∃ L C : Band, RegularL b b q L C ∧ L.card = 1 ∧ C.card = 1 ∧
      ∀ x : ℝ, 0 < x → y+δ ≤ log x → log x ≤ y+log q-δ → x ∈ C.carrier := by
  have B := log_pos hq
  have hb0 := zero_lt_one.trans hb
  have hq0 := zero_lt_one.trans hq
  obtain ⟨L,lc,ll,l⟩ := single (lt_add_of_pos_right y B)
  obtain ⟨C,cc,cl,c⟩ := single (show y+δ < y+log q-δ by linarith)
  have hlow : 1/(b:ℝ) ≤ exp y := by simpa only [one_div,exp_neg,exp_log hb0] using exp_le_exp.mpr hl
  have hhigh : exp (y+log q) ≤ b := by simpa only [exp_log hb0] using exp_le_exp.mpr hr
  have sub : C.carrier ⊆ L.carrier := by
    intro z hz
    obtain ⟨h₁,h₂⟩ := (c z).mp hz
    exact (l z).mpr ⟨(exp_le_exp.mpr (by linarith : y ≤ y+δ)).trans h₁,
      h₂.trans (exp_le_exp.mpr (by linarith))⟩
  refine ⟨L,C,?_,lc,cc,fun x hx a e => (c x).mpr
    ⟨(le_log_iff_exp_le hx).mp a,(log_le_iff_le_exp hx).mp e⟩⟩
  refine ⟨?_,?_,⟨?_,by rw [ll]; ring⟩,sub,?_,by rw [cl]; linarith⟩
  · intro z hz
    obtain ⟨a,e⟩ := (l z).mp hz
    exact ⟨hlow.trans a,e.trans hhigh⟩
  · rw [lc]
    have : 0 < b := by exact_mod_cast hb0
    exact Nat.one_le_iff_ne_zero.mpr (pow_ne_zero _ this.ne')
  · intro x hx
    let n : ℤ := ⌈(y-log x)/log q⌉
    have n₁ := (div_le_iff₀ B).mp (show (y-log x)/log q ≤ n from Int.le_ceil _)
    have n₂ := (lt_div_iff₀ B).mp (show (n:ℝ)-1 < (y-log x)/log q by
      have := Int.ceil_lt_add_one ((y-log x)/log q)
      unfold n
      linarith)
    have hp := mul_pos hx (zpow_pos hq0 n)
    refine ⟨n,(l _).mpr ?_⟩
    rw [← le_log_iff_exp_le hp, ← log_le_iff_le_exp hp,log_mul hx.ne' (zpow_pos hq0 n).ne',log_zpow]
    constructor <;> linarith
  · intro x hx z hz
    have hx0 := C.pos_of_mem hx
    have hxl := ((l x).mp (sub hx)).1
    have h₁ := ((c x).mp hx).1
    have h₂ := ((c x).mp hx).2
    rw [exp_add] at h₁
    have h₃ := mul_le_mul_of_nonneg_right h₂ (exp_pos δ).le
    rw [← exp_add,sub_add_cancel] at h₃
    have shift {s : ℝ} (hs₀ : 1/(b:ℝ) ≤ s) (hs₁ : 0 < s) :
        s + 1/(b:ℝ)^100 < s * exp δ := by
      have a := mul_le_mul_of_nonneg_left hs₀ hδ.le
      have e := mul_le_mul_of_nonneg_left (add_one_le_exp δ) hs₁.le
      linarith only [hbuf,a,e]
    have incl : Set.Ioo (exp y) (exp (y+log q)) ⊆ L.carrier :=
      fun r h => (l r).mpr ⟨h.1.le,h.2.le⟩
    apply interior_maximal incl isOpen_Ioo
    obtain ⟨hm,hp⟩ := abs_le.mp hz
    exact ⟨by linarith only [hm,(shift hlow (exp_pos y)).trans_le h₁],
      by linarith only [hp,(shift (hlow.trans hxl) hx0).trans_le h₃]⟩

end FieldTarget.OrbitOneBand

#print axioms FieldTarget.OrbitOneBand.pair

/-!
# A common one-interval band for any finite weighted average of shifts

The prescribed shifts and coefficients are fixed before the interval
is selected. Every shift uses the same Gaussian variance and prime center.
-/
namespace FieldTarget.OrbitOneRead
open Real Finset
open OAI.NumberTheory.ExtendedRiemannHypothesis.Primes
open OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Gaussian
open OrbitOneAverage (cut)

theorem weighted {b q : ℕ} {v R X δ T ε : ℝ}
    (hq : 1 < (q:ℝ)) (hb : 1 < (b:ℝ)) (hv : 1 ≤ v) (hX : 0 < X)
    (hR : R + log q ≤ log b) (hδ : 0 < δ) (hs : 2*δ < log q)
    (hbuf : 1/(b:ℝ)^100 < δ*(1/(b:ℝ))) (hloss : 2*δ ≤ 1/(b:ℝ)^3)
    (hT : 0 ≤ T)
    (S : Finset ℝ) (a : ℝ → ℝ) (ha : ∀ s ∈ S, 0 ≤ a s) (ha1 : ∑ s ∈ S, a s = 1)
    (hs0 : ∀ s ∈ S, 0 < s)
    (w : Nat.Primes → ℝ) (hw : ∀ p, 0 ≤ w p)
    (P : Finset Nat.Primes)
    (hP : ∀ s ∈ S, ∀ p : Nat.Primes, |log p.val - log X + log s| ≤ R → p ∈ P)
    (hcost : (∑ p ∈ P, w p)*(2*δ) < ε)
    (hread : ∀ s ∈ S, T + ε ≤
      ∑' p : Nat.Primes, w p * (if |log p.val - log X + log s| ≤ R then
        weight (log q) v (log p.val - log X + log s) else 0)) :
    ∃ L C : Band, RegularL b b q L C ∧ L.card = 1 ∧ C.card = 1 ∧
      T < ∑ s ∈ S, a s * C.weight (s / X) w := by
  classical
  let x (z : ℝ × Nat.Primes) := log z.2.val - log X + log z.1
  let u (z : ℝ × Nat.Primes) := if |x z| ≤ R then a z.1 * w z.2 else 0
  have hu (z) (hz : z ∈ S ×ˢ P) : 0 ≤ u z := by
    unfold u
    split
    · exact mul_nonneg (ha _ (mem_product.mp hz).1) (hw _)
    · exact le_rfl
  have support (z) (_hz : z ∈ S ×ˢ P) (h : u z ≠ 0) : |x z| ≤ R := by
    by_contra hn
    exact h (ite_eq_right hn)
  have mass : (∑ z ∈ S ×ˢ P, u z) ≤ ∑ p ∈ P, w p := by
    rw [sum_product]
    calc
      _ ≤ ∑ s ∈ S, a s * ∑ p ∈ P, w p := by
        refine sum_le_sum fun s h => ?_
        rw [mul_sum]
        refine sum_le_sum fun p _ => ?_
        unfold u
        split
        · exact le_rfl
        · exact mul_nonneg (ha _ h) (hw _)
      _ = _ := by rw [← sum_mul,ha1,one_mul]
  have he : T + (∑ z ∈ S ×ˢ P, u z)*(2*δ) <
      ∑ z ∈ S ×ˢ P, u z * weight (log q) v (x z) := by
    apply lt_of_lt_of_le (add_lt_add_right
      ((mul_le_mul_of_nonneg_right mass (by positivity : 0 ≤ 2*δ)).trans_lt hcost) T)
    rw [sum_product]
    calc
      _ = ∑ s ∈ S, a s * (T+ε) := by rw [← sum_mul,ha1,one_mul]
      _ ≤ _ := by
        refine sum_le_sum fun s h => ?_
        have hr := hread s h
        rw [tsum_eq_sum (s := P)] at hr
        · refine (mul_le_mul_of_nonneg_left hr (ha s h)).trans_eq ?_
          rw [mul_sum]
          refine sum_congr rfl fun p _ => ?_
          simp only [u,x,ite_mul,mul_ite,mul_zero,zero_mul,mul_assoc]
        · intro p hp
          rw [ite_eq_right (fun h' => hp (hP s h p h')),mul_zero]
  obtain ⟨y,hy,hy',hwin⟩ := OrbitOneAverage.choose _ x u hv hδ.le hs.le hT hu support he
  obtain ⟨L,C,reg,lc,cc,read⟩ := OrbitOneBand.pair (y := y) hq hb
    (by linarith) (by linarith) hδ hs hbuf hloss
  refine ⟨L,C,reg,lc,cc,hwin.trans_le ?_⟩
  rw [sum_product]
  refine sum_le_sum fun s h => ?_
  calc
    _ ≤ ∑ p ∈ P, a s * (if p ∈ C.primes (s/X) then w p else 0) := by
      refine sum_le_sum fun p _ => ?_
      have hn : 0 ≤ a s * (if p ∈ C.primes (s/X) then w p else 0) :=
        mul_nonneg (ha _ h) (by split <;> [exact hw p; exact le_rfl])
      split
      · next hz =>
          have hp : 0 < (p.val:ℝ) := by exact_mod_cast p.property.pos
          have hs' := hs0 s h
          have hm : p ∈ C.primes (s/X) := by
            rw [Band.mem_primes]
            have eq : log (s/X * p.val) = x (s,p) := by
              rw [log_mul (by positivity) hp.ne',log_div hs'.ne' hX.ne']
              unfold x
              ring
            apply read _ (by positivity)
            · rw [eq]; linarith only [hz.2]
            · rw [eq]; linarith only [hz.1]
          rw [ite_eq_left hm]
          unfold u
          split
          · exact le_rfl
          · exact mul_nonneg (ha s h) (hw p)
      · exact hn
    _ ≤ _ := by
      rw [← mul_sum,← sum_filter,Band.weight]
      exact mul_le_mul_of_nonneg_left (sum_le_sum_of_subset_of_nonneg
        (fun _ hp => (mem_filter.mp hp).2) (fun p _ _ => hw p)) (ha _ h)

end FieldTarget.OrbitOneRead

#print axioms FieldTarget.OrbitOneRead.weighted


/-!
# A numerical cost at physical mass b
At X = b^102 the one-interval trim b^(-98) costs less than b^(-51)
on the entire prime window. Use any stronger input surplus.
-/
namespace FieldTarget.OrbitOneRead
open Real Finset
open OAI.NumberTheory.ExtendedRiemannHypothesis.Primes
open OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Gaussian

theorem physical {b q : ℕ} {v R T : ℝ}
    (hq : 1 < (q:ℝ)) (hb : 1 < (b:ℝ)) (hv : 1 ≤ v)
    (hlog : 10 ≤ log b) (hlarge : 104 * log b ≤ b) (hR : R + log q ≤ log b)
    (hT : 0 ≤ T)
    (S : Finset ℝ) (a : ℝ → ℝ) (ha : ∀ s ∈ S, 0 ≤ a s) (ha1 : ∑ s ∈ S, a s = 1)
    (hs : ∀ s ∈ S, 0 < s ∧ |log s| + R ≤ 2 * log b)
    (w : Nat.Primes → ℝ) (hw : ∀ p, 0 ≤ w p) (hw' : ∀ p, w p ≤ log p.val / p.val)
    (hread : ∀ s ∈ S, T + 1/(b:ℝ)^51 ≤
      ∑' p : Nat.Primes, w p * (if |log p.val - log (Xval b b) + log s| ≤ R then
        weight (log q) v (log p.val - log (Xval b b) + log s) else 0)) :
    ∃ L C : Band, RegularL b b q L C ∧ L.card = 1 ∧ C.card = 1 ∧
      T < ∑ s ∈ S, a s * C.weight (s / Xval b b) w := by
  let X := Xval b b
  let L := X/(b:ℝ)^2
  let U := X*(b:ℝ)^2
  have b0 := zero_lt_one.trans hb
  have X0 : 0 < X := by unfold X Xval; positivity
  have L0 : 0 < L := by unfold L; positivity
  have U0 : 0 < U := by unfold U; positivity
  have hu : log U ≤ b := by
    unfold U X Xval
    simp (disch := positivity) only [log_mul,log_pow]
    push_cast
    linarith only [hlarge]
  obtain ⟨P,pc,_,mem⟩ := OrbitWindow.interval L0 U0
  have supp (s) (h : s ∈ S) (p : Nat.Primes)
      (hp : |log p.val - log X + log s| ≤ R) : p ∈ P := by
    have p0 : 0 < (p.val:ℝ) := by exact_mod_cast p.property.pos
    have h₁ := (hs s h).2
    have h₂ := le_abs_self (log s)
    have h₃ := neg_le_abs (log s)
    rw [abs_le] at hp
    rw [mem,← log_le_log_iff L0 p0,← log_le_log_iff p0 U0]
    unfold L U
    rw [log_div X0.ne' (by positivity),log_mul X0.ne' (by positivity),log_pow]
    push_cast
    constructor <;> linarith only [h₁,h₂,h₃,hp]
  have mass : ∑ p ∈ P, w p ≤ U*(b/L) := by
    have h := sum_le_card_nsmul P w ((b:ℝ)/L) fun p hp =>
      (hw' p).trans (OrbitWeights.point L0 hu b0 ((mem p).mp hp))
    rw [nsmul_eq_mul] at h
    exact h.trans (mul_le_mul_of_nonneg_right pc (by positivity))
  have q2 : 2 ≤ (q:ℝ) := by exact_mod_cast (show 2 ≤ q by exact_mod_cast hq)
  have B : 1/2 ≤ log q := by
    have hx := one_sub_inv_le_log_of_pos (by norm_num : (0:ℝ) < 2)
    norm_num at hx
    exact le_trans (by linarith : (1:ℝ)/2 ≤ log 2) (log_le_log (by norm_num) q2)
  have h2 := log_le_self (by norm_num : (0:ℝ) ≤ 2)
  refine weighted (δ := 1/(b:ℝ)^98) hq hb hv X0 hR (by positivity) ?_ ?_ ?_
    hT S a ha ha1 (fun s h => (hs s h).1) w hw P supp ?_ hread
  · apply lt_of_lt_of_le _ B
    rw [← log_lt_log_iff (by positivity) (by positivity)]
    simp (disch := positivity) only [log_div,log_mul,log_pow,log_one]
    push_cast
    linarith
  · rw [← log_lt_log_iff (by positivity) (by positivity)]
    simp (disch := positivity) only [log_div,log_mul,log_pow,log_one]
    push_cast
    linarith
  · rw [← log_le_log_iff (by positivity) (by positivity)]
    simp (disch := positivity) only [log_div,log_mul,log_pow,log_one]
    push_cast
    linarith
  · refine lt_of_le_of_lt (mul_le_mul_of_nonneg_right mass (by positivity)) ?_
    unfold U L
    rw [← log_lt_log_iff (by positivity) (by positivity)]
    simp (disch := positivity) only [log_div,log_mul,log_pow,log_one]
    push_cast
    linarith

end FieldTarget.OrbitOneRead

#print axioms FieldTarget.OrbitOneRead.physical
