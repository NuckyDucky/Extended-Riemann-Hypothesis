import Mathlib.NumberTheory.ArithmeticFunction.Moebius
import Mathlib.NumberTheory.Harmonic.Bounds
import Mathlib.Data.Nat.Totient
import Mathlib.Data.Nat.Sqrt
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

open Finset ArithmeticFunction
noncomputable section
namespace OrbSieve30

/- Unnormalized Selberg weights. Using k in place of φ(k) costs at most
   a factor two in the harmonic estimate and keeps the error elementary. -/
abbrev S (z : ℕ) := Icc 1 z
def m (d : ℕ) : ℝ := moebius d
def g (d : ℕ) := m d / d
def G (z : ℕ) := ∑ d ∈ S z, (m d)^2 / d
def b (z d : ℕ) := ∑ k ∈ S z, if d ∣ k then m (k/d) * g k else 0

theorem G_one {z : ℕ} (hz : 1 ≤ z) : 1 ≤ G z := by
  have h := single_le_sum (f := fun d : ℕ => m d ^ 2 / d)
    (s := S z) (fun i _ => by positivity) (show 1 ∈ S z by simp [S,hz])

  norm_num [m] at h
  exact h

theorem inv_sq (z : ℕ) : (∑ d ∈ S z, 1 / (d:ℝ)^2) ≤ 2 := by
  induction z with
  | zero => simp [S]
  | succ z _ =>
    suffices ∀ n : ℕ, (∑ d ∈ S n, 1 / (d:ℝ)^2) ≤ 2 - 2 / (n+1:ℝ) from
      (this _).trans (sub_le_self _ (by positivity))
    intro n
    induction n with
    | zero => simp [S]
    | succ n ih =>
      rw [show S (n+1) = insert (n+1) (S n) by ext; simp [S]; omega,
        sum_insert (by simp [S]), Nat.cast_add, Nat.cast_one]
      refine (add_le_add le_rfl ih).trans ?_
      field_simp
      nlinarith

/-- Overcount each n by its representations d²k with squarefree k. -/
theorem log_G (z : ℕ) : Real.log ((z:ℝ)+1) ≤ 2 * G z := by
  have h := log_add_one_le_harmonic z
  simp only [Nat.cast_add,Nat.cast_one,harmonic_eq_sum_Icc,Rat.cast_sum,
    Rat.cast_inv,Rat.cast_natCast] at h
  let f (n d k : ℕ) := if d^2*k = n then 1/(d:ℝ)^2 * (m k ^ 2 / k) else 0
  have hn (n d k : ℕ) : 0 ≤ f n d k := by unfold f; split <;> positivity
  refine h.trans ?_
  calc
    _ ≤ ∑ n ∈ S z, ∑ d ∈ S z, ∑ k ∈ S z, f n d k := by
      apply sum_le_sum
      intro n hmem
      obtain ⟨d,k,rfl,hs⟩ := exists_sq_mul_squarefree n
      obtain ⟨hp,hl⟩ := mem_Icc.mp hmem
      have hd : d ∈ S z := mem_Icc.mpr ⟨by by_contra! h; have : d = 0 := (by omega); simp [this] at hp,
        (Nat.le_of_dvd hp (dvd_mul_of_dvd_left (dvd_pow_self d (by decide : 2 ≠ 0)) k)).trans hl⟩
      have hk : k ∈ S z := mem_Icc.mpr ⟨by by_contra! h; have : k = 0 := (by omega); simp [this] at hp,
        (Nat.le_of_dvd hp (dvd_mul_left k _)).trans hl⟩
      refine le_trans ?_ (single_le_sum (f := fun a => ∑ j ∈ S z, f (d^2*k) a j)
        (fun a _ => sum_nonneg fun j _ => hn _ a j) hd)
      refine le_trans ?_ (single_le_sum (f := fun j => f (d^2*k) d j) (fun j _ => hn _ d j) hk)
      have hm : m k ^ 2 = 1 := by unfold m; exact_mod_cast moebius_sq_eq_one_of_squarefree hs
      simp [f,hm,mul_comm]
    _ ≤ (∑ d ∈ S z, 1/(d:ℝ)^2) * G z := by
      rw [sum_comm,sum_mul]
      apply sum_le_sum
      intro d _
      rw [sum_comm,G,mul_sum]
      apply sum_le_sum
      intro k _
      simp only [f,sum_ite_eq]
      split <;> [exact le_rfl; positivity]
    _ ≤ _ := mul_le_mul_of_nonneg_right (inv_sq z) (by unfold G; exact sum_nonneg fun _ _ => by positivity)

/-- Möbius cancellation over the divisibility interval [l,k]. -/
theorem invert_aux {k l z : ℕ} (hk : k ∈ S z) (hl : l ∈ S z) :
    (∑ d ∈ S z with l ∣ d ∧ d ∣ k, m (k/d)) = if k = l then 1 else 0 := by
  obtain ⟨hp,hu⟩ := mem_Icc.mp hk
  have lp := (mem_Icc.mp hl).1
  by_cases h : l ∣ k
  · have hp' : 0 < k / l := Nat.div_pos (Nat.le_of_dvd hp h) lp
    calc
      _ = ∑ e ∈ (k/l).divisors, m e := by
        apply sum_bij' (fun d _ => k/d) (fun e _ => k/e)
        · intro d hd
          obtain ⟨_, hld, hdk⟩ := mem_filter.mp hd
          exact Nat.mem_divisors.mpr ⟨(Nat.div_dvd_div_iff_left hp hdk h).mpr hld,hp'.ne'⟩
        · intro e he
          have he' := (Nat.mem_divisors.mp he).1
          have hek := dvd_trans he' (Nat.div_dvd_of_dvd h)
          have hed := Nat.div_dvd_of_dvd hek
          have hpos := Nat.div_pos (Nat.le_of_dvd hp hek) (Nat.pos_of_dvd_of_pos hek hp)
          refine mem_filter.mpr ⟨mem_Icc.mpr ⟨hpos,(Nat.div_le_self k e).trans hu⟩,?_,hed⟩
          rw [← Nat.div_dvd_div_iff_left hp hed h,Nat.div_div_self hek (by omega)]
          exact he'
        · intro d hd
          exact Nat.div_div_self (mem_filter.mp hd).2.2 (by omega)
        · intro e he
          exact Nat.div_div_self (dvd_trans (Nat.mem_divisors.mp he).1 (Nat.div_dvd_of_dvd h)) (by omega)
        · intros; rfl
      _ = _ := by
        have hh : k/l = 1 ↔ k = l := by
          constructor
          · intro h1
            simpa [h1] using (Nat.mul_div_cancel' h).symm
          · rintro rfl; exact Nat.div_self lp
        have t := congrArg (fun f : ArithmeticFunction ℤ => f (k/l)) moebius_mul_coe_zeta
        simp only [coe_mul_zeta_apply,ArithmeticFunction.one_apply,hh] at t
        unfold m
        split_ifs with he <;> simp [he] at t ⊢ <;> exact_mod_cast t
  · have hempty : (S z).filter (fun d => l ∣ d ∧ d ∣ k) = ∅ := by
      ext d; simp only [mem_filter,notMem_empty,iff_false]
      exact fun hd => h (dvd_trans hd.2.1 hd.2.2)
    rw [hempty,sum_empty,ite_eq_right (by rintro rfl; exact h (dvd_refl _))]

theorem invert {l z : ℕ} (hl : l ∈ S z) :
    (∑ d ∈ S z, if l ∣ d then b z d else 0) = g l := by
  unfold b
  simp_rw [ite_sum_zero]
  rw [sum_comm]
  calc
    _ = ∑ k ∈ S z, (if k = l then (1:ℝ) else 0) * g k := by
      apply sum_congr rfl
      intro k hk
      rw [← invert_aux hk hl,sum_mul,sum_filter]
      apply sum_congr rfl
      intro d _
      by_cases h1 : l ∣ d <;> by_cases h2 : d ∣ k <;> simp [h1,h2]
    _ = _ := by simp [ite_mul,hl]

theorem gcd_sum {z d e : ℕ} (hd : d ∈ S z) (_he : e ∈ S z) :
    (Nat.gcd d e : ℝ) = ∑ l ∈ S z,
      if l ∣ d ∧ l ∣ e then (Nat.totient l : ℝ) else 0 := by
  have hp : 0 < d := (mem_Icc.mp hd).1
  have hg := Nat.gcd_pos_of_pos_left e hp
  have hf : (S z).filter (fun l => l ∣ d ∧ l ∣ e) = (Nat.gcd d e).divisors := by
    ext l
    rw [mem_filter,Nat.mem_divisors,Nat.dvd_gcd_iff]
    constructor
    · exact fun h => ⟨h.2,hg.ne'⟩
    · intro h
      exact ⟨mem_Icc.mpr ⟨Nat.pos_of_dvd_of_pos h.1.1 hp,
        (Nat.le_of_dvd hp h.1.1).trans (mem_Icc.mp hd).2⟩,h.1⟩
  rw [← sum_filter,hf,← Nat.cast_sum,Nat.sum_totient]

theorem main_form (z : ℕ) :
    (∑ d ∈ S z, ∑ e ∈ S z, b z d * b z e * (Nat.gcd d e:ℝ)) ≤ G z := by
  let t (l d : ℕ) := if l ∣ d then b z d else 0
  calc
    _ = ∑ d ∈ S z, ∑ e ∈ S z, ∑ l ∈ S z, (Nat.totient l:ℝ) * t l d * t l e := by
      apply sum_congr rfl
      intro d hd
      apply sum_congr rfl
      intro e he
      rw [gcd_sum hd he,mul_sum]
      apply sum_congr rfl
      intro l _
      by_cases ha : l ∣ d <;> by_cases hb : l ∣ e <;> simp [t,ha,hb] <;> ring
    _ = ∑ l ∈ S z, (Nat.totient l:ℝ) * g l ^ 2 := by
      simp_rw [show ∀ d, (∑ e ∈ S z, ∑ l ∈ S z, (Nat.totient l:ℝ) * t l d * t l e) =
        ∑ l ∈ S z, ∑ e ∈ S z, (Nat.totient l:ℝ) * t l d * t l e from fun d => sum_comm]
      rw [sum_comm]
      apply sum_congr rfl
      intro l hl
      rw [← invert hl,sq,← mul_assoc]
      simp only [t,← mul_sum,← sum_mul]
    _ ≤ _ := by
      apply sum_le_sum
      intro l hl
      have hp : 0 < l := (mem_Icc.mp hl).1
      have h : (Nat.totient l:ℝ) ≤ l := by exact_mod_cast Nat.totient_le l
      refine (mul_le_mul_of_nonneg_right h (sq_nonneg (g l))).trans ?_
      unfold g
      field_simp
      exact le_rfl

def count (x h L : ℕ) := ((Ioc x (x+h)).filter (L ∣ ·)).card

theorem count_error (x h : ℕ) {L : ℕ} (hp : 0 < L) :
    |(count x h L:ℝ) - (h:ℝ)/L| ≤ 1 := by
  let u (n : ℕ) := (range n.succ).filter (fun i => i ≠ 0 ∧ L ∣ i)
  have he : (Ioc x (x+h)).filter (L ∣ ·) = u (x+h) \ u x := by
    ext i
    simp only [u,mem_filter,mem_Ioc,mem_sdiff,mem_range]
    by_cases hi : L ∣ i <;> simp [hi] <;> omega
  have hu : u x ⊆ u (x+h) := by
    intro i hi
    exact mem_filter.mpr ⟨mem_range.mpr (by have := mem_range.mp (mem_filter.mp hi).1; omega),
      (mem_filter.mp hi).2⟩
  unfold count
  rw [he,card_sdiff_of_subset hu,Nat.cast_sub (card_le_card hu)]
  unfold u
  rw [Nat.card_multiples',Nat.card_multiples']
  have hm (n : ℕ) : (n%L:ℕ) + (L:ℝ) * (n/L:ℕ) = n := by exact_mod_cast Nat.mod_add_div n L
  have hm' (n : ℕ) : ((n%L:ℕ):ℝ) < L := by exact_mod_cast Nat.mod_lt n hp
  have h1 := hm (x+h)
  rw [Nat.cast_add] at h1
  rw [abs_le]
  constructor <;> field_simp <;> linarith [hm x,hm' x,hm' (x+h),Nat.cast_nonneg (α := ℝ) (x%L),
    Nat.cast_nonneg (α := ℝ) ((x+h)%L)]
def w (z d : ℕ) := (d:ℝ) * b z d
def W (z n : ℕ) := ∑ d ∈ S z, if d ∣ n then w z d else 0

theorem w_bound {z d : ℕ} (_hd : d ∈ S z) : |w z d| ≤ z := by
  have hm (i : ℕ) : |m i| ≤ 1 := by unfold m; exact_mod_cast abs_moebius_le_one (n := i)
  rw [w,b,mul_sum]
  refine le_trans (abs_sum_le_sum_abs _ _) ?_
  calc
    _ ≤ ∑ _k ∈ S z, (1:ℝ) := by
      apply sum_le_sum
      intro k hk
      split
      next h =>
        have hp : 0 < k := (mem_Icc.mp hk).1
        have hd' : (d:ℝ) ≤ k := by exact_mod_cast Nat.le_of_dvd hp h
        rw [g,abs_mul,abs_mul,abs_div,Nat.abs_cast,Nat.abs_cast]
        calc
          _ ≤ (d:ℝ) * (1 * (1/k)) := by gcongr <;> apply hm
          _ ≤ 1 := by rw [one_mul,← mul_div_assoc,mul_one]; exact div_le_one_of_le₀ hd' (by positivity)
      next => norm_num
    _ = _ := by simp [S]

theorem pair_bound (x h : ℕ) {z d e : ℕ} (hd : d ∈ S z) (he : e ∈ S z) :
    (∑ n ∈ Ioc x (x+h), (if d ∣ n then w z d else 0) * (if e ∣ n then w z e else 0)) ≤
      h * (b z d * b z e * (Nat.gcd d e:ℝ)) + (z:ℝ)^2 := by
  have hp := Nat.lcm_pos (show 0 < d from (mem_Icc.mp hd).1) (show 0 < e from (mem_Icc.mp he).1)
  have hmul : (Nat.gcd d e:ℝ) * Nat.lcm d e = (d:ℝ)*e := by exact_mod_cast Nat.gcd_mul_lcm d e
  have hm : (h:ℝ) / Nat.lcm d e * (w z d * w z e) =
      h * (b z d * b z e * (Nat.gcd d e:ℝ)) := by
    unfold w
    field_simp
    linear_combination (h:ℝ) * b z d * b z e * (-hmul)
  calc
    _ = (count x h (Nat.lcm d e):ℝ) * (w z d * w z e) := by
      rw [count,← nsmul_eq_mul,← sum_const,sum_filter]
      apply sum_congr rfl
      intro n _
      by_cases a : d ∣ n <;> by_cases c : e ∣ n <;> simp [Nat.lcm_dvd_iff,a,c]
    _ ≤ _ := by
      rw [← hm,← sub_le_iff_le_add',← sub_mul]
      refine (le_abs_self _).trans ?_
      rw [abs_mul,abs_mul,sq]
      exact (mul_le_mul (count_error x h hp)
        (mul_le_mul (w_bound hd) (w_bound he) (abs_nonneg _) (by positivity))
        (by positivity) zero_le_one).trans (by rw [one_mul])


/-- All positive integers in an arbitrary translated interval, including both
the diagonal and off-diagonal contributions of the divisor square. -/
theorem square_bound (x h z : ℕ) :
    ∑ n ∈ Ioc x (x+h), W z n ^ 2 ≤ (h:ℝ)*G z + (z:ℝ)^4 := by
  let F (n d : ℕ) := if d ∣ n then w z d else 0
  calc
    _ = ∑ d ∈ S z, ∑ e ∈ S z, ∑ n ∈ Ioc x (x+h), F n d * F n e := by
      simp_rw [show ∀ d, (∑ e ∈ S z, ∑ n ∈ Ioc x (x+h), F n d * F n e) =
        ∑ n ∈ Ioc x (x+h), ∑ e ∈ S z, F n d * F n e from fun d => sum_comm]
      rw [sum_comm (s := S z)]
      simp only [W,F,sq,← mul_sum,← sum_mul]
    _ ≤ ∑ d ∈ S z, ∑ e ∈ S z, ((h:ℝ) * (b z d*b z e*Nat.gcd d e) + (z:ℝ)^2) :=
      sum_le_sum fun d hd => sum_le_sum fun e he => pair_bound x h hd he
    _ = (h:ℝ)*(∑ d ∈ S z, ∑ e ∈ S z, b z d*b z e*Nat.gcd d e) + (z:ℝ)^4 := by
      simp only [sum_add_distrib,← mul_sum,sum_const,nsmul_eq_mul]
      simp [S]
      <;> ring
    _ ≤ _ := by gcongr; apply main_form

theorem W_prime {p z : ℕ} (hp : p.Prime) (hz : 1 ≤ z) (h : z < p) : W z p = G z := by
  rw [W,sum_eq_single_of_mem 1 (show 1 ∈ S z by simp [S,hz])]
  · simp only [one_dvd,ite_true,w,b,g,G,Nat.cast_one,one_mul,Nat.div_one]
    apply sum_congr rfl
    intros; ring
  · intro d hd hne
    have hv : ¬ d ∣ p := fun dv => hne ((Nat.prime_def_lt.mp hp).2 d
        (lt_of_le_of_lt (mem_Icc.mp hd).2 h) dv)
    simp [hv]

theorem large {x h z : ℕ} (hz : 1 ≤ z) (hu : z ^ 4 ≤ h)
    {s : Finset ℕ} (hs : s ⊆ Ioc x (x+h)) (hp : ∀ n ∈ s, n.Prime ∧ z < n) :
    (s.card:ℝ) * G z ≤ 2 * h := by
  have hg := G_one hz
  have hg' : 0 < G z := by linarith
  apply le_of_mul_le_mul_right _ hg'
  calc
    _ = ∑ _n ∈ s, G z ^ 2 := by rw [sum_const,nsmul_eq_mul,sq,mul_assoc]
    _ = ∑ n ∈ s, W z n ^ 2 := sum_congr rfl fun n hn => by
      rw [W_prime (hp n hn).1 hz (hp n hn).2]
    _ ≤ ∑ n ∈ Ioc x (x+h), W z n ^ 2 := sum_le_sum_of_subset_of_nonneg hs fun _ _ _ => sq_nonneg _
    _ ≤ _ := (square_bound x h z).trans (by
      have hh : (z:ℝ)^4 ≤ h := by exact_mod_cast hu
      nlinarith [mul_le_mul_of_nonneg_left hg (Nat.cast_nonneg (α := ℝ) h)])

/-- Elementary short interval prime count, with a uniform constant. -/
theorem prime_count {x h : ℕ} (hh : 1 < h) {s : Finset ℕ}
    (hs : s ⊆ Ioc x (x+h)) (hp : ∀ p ∈ s, p.Prime) :
    (s.card:ℝ) ≤ 20*h / Real.log h := by
  let z := h.sqrt.sqrt
  have hz : 1 ≤ z := Nat.sqrt_pos.mpr (Nat.sqrt_pos.mpr (by omega))
  have hu : z ^ 4 ≤ h := by
    rw [show 4 = 2*2 by decide,pow_mul,← Nat.le_sqrt',← Nat.le_sqrt']
  have hv : h < (z+1)^4 := by
    rw [show 4 = 2*2 by decide,pow_mul,← Nat.sqrt_lt',← Nat.sqrt_lt']
    exact Nat.lt_succ_self _
  have hhr : (1:ℝ) < h := by exact_mod_cast hh
  have hl : Real.log h ≤ 4*Real.log ((z:ℝ)+1) := by
    have hk := Real.log_le_log (zero_lt_one.trans hhr)
      (show (h:ℝ) ≤ ((z:ℝ)+1)^4 by exact_mod_cast hv.le)
    rw [Real.log_pow] at hk
    norm_num at hk
    exact hk
  let a := s.filter (fun p => z < p)
  let c := s.filter (fun p => ¬ z < p)
  have ha : (a.card:ℝ)*G z ≤ 2*h := large hz hu ((filter_subset _ _).trans hs)
    (fun p h => ⟨hp p (mem_filter.mp h).1,(mem_filter.mp h).2⟩)
  have hc : (c.card:ℝ) ≤ z := by
    have sub : c ⊆ S z := fun p h => mem_Icc.mpr ⟨(hp p (mem_filter.mp h).1).pos,
      le_of_not_gt (mem_filter.mp h).2⟩
    have hc' : c.card ≤ z := by simpa [S] using card_le_card sub
    exact_mod_cast hc'
  apply (le_div_iff₀ (Real.log_pos hhr)).mpr
  have he : s.card = a.card + c.card := (card_filter_add_card_filter_not (fun p => z < p)).symm
  rw [he,Nat.cast_add,add_mul]
  have ha' : (a.card:ℝ)*Real.log h ≤ 16*h := by
    nlinarith [mul_le_mul_of_nonneg_left (show Real.log h ≤ 8*G z by linarith [log_G z])
      (Nat.cast_nonneg (α := ℝ) a.card)]
  have hc' : (c.card:ℝ)*Real.log h ≤ 4*h := by
    have hl' : Real.log h ≤ 4*z := by
      linarith [Real.log_le_sub_one_of_pos (show 0 < (z:ℝ)+1 by positivity)]
    have hsq : (z:ℝ)^2 ≤ h := by
      exact_mod_cast (Nat.pow_le_pow_right hz (show 2 ≤ 4 by decide)).trans hu
    nlinarith [mul_le_mul hc hl' (Real.log_pos hhr).le (Nat.cast_nonneg (α := ℝ) z)]
  linarith


theorem weight {X H C ν : ℝ} (s : Finset ℕ)
    (hx : 1 < X) (hy : 1 < H) (hc : 0 ≤ C) (hv : 0 < ν)
    (hl : X ^ ν ≤ H) (hp : ∀ p ∈ s, 0 < p ∧ (p:ℝ) ≤ X^2)
    (hcard : (s.card:ℝ) ≤ C*H/Real.log H) :
    ∑ p ∈ s, Real.log (p:ℝ) ≤ (2*C/ν)*H := by
  have xp := zero_lt_one.trans hx
  have yp := zero_lt_one.trans hy
  have ln := Real.log_pos hy
  have h := Real.log_le_log (Real.rpow_pos_of_pos xp ν) hl
  rw [Real.log_rpow xp] at h
  calc
    _ ≤ ∑ _p ∈ s, (2:ℝ)*Real.log X := by
      apply sum_le_sum
      intro p hpp
      obtain ⟨h1,h2⟩ := hp p hpp
      have hi := Real.log_le_log (show 0 < (p:ℝ) by exact_mod_cast h1) h2
      simpa [Real.log_pow] using hi
    _ = s.card * (2*Real.log X) := by rw [sum_const,nsmul_eq_mul]
    _ ≤ C*H/Real.log H * (2*Real.log X) :=
      mul_le_mul_of_nonneg_right hcard (mul_nonneg (by norm_num) (Real.log_pos hx).le)
    _ ≤ _ := by
      field_simp
      linarith only [mul_le_mul_of_nonneg_left h hc]

/-- Rounding outward also admits primes on both endpoints and negative left endpoints. -/
theorem interval_subset {s : Finset ℕ} {x H : ℝ} {h : ℕ}
    (hH : H + 2 ≤ h) (hp : ∀ p ∈ s, p.Prime ∧ x ≤ p ∧ (p:ℝ) ≤ x + H) :
    s ⊆ Ioc (⌊x⌋₊ - 1) (⌊x⌋₊ - 1 + h) := by
  intro p hmem
  obtain ⟨hpp,hl,hu⟩ := hp p hmem
  have hf : ⌊x⌋₊ ≤ p := by simpa using Nat.floor_le_floor hl
  have hf' : ⌊x⌋₊ ≤ ⌊x⌋₊ - 1 + 1 := by omega
  have hf'' : (⌊x⌋₊:ℝ) ≤ ((⌊x⌋₊ - 1:ℕ):ℝ) + 1 := by exact_mod_cast hf'
  apply mem_Ioc.mpr
  constructor
  · have := hpp.pos
    omega
  · exact_mod_cast (show (p:ℝ) ≤ ((⌊x⌋₊ - 1:ℕ):ℝ) + h by linarith [Nat.lt_floor_add_one x])

/-- Rows-sieve with explicit constants. The parameter K expresses X^ν ≤ K H.
No lower comparison between p and X is required. -/
theorem rows_sieve {s : Finset ℕ} {x H X K ν : ℝ}
    (hx : 1 < X) (hv : 0 < ν) (hK : 1 ≤ K) (hH : 1 ≤ H)
    (hl : X ^ ν ≤ K * H)
    (hp : ∀ p ∈ s, p.Prime ∧ x ≤ p ∧ (p:ℝ) ≤ x + H ∧ (p:ℝ) ≤ X^2) :
    ∑ p ∈ s, Real.log (p:ℝ) ≤ (40*(K+3)/ν)*H := by
  let h := ⌈K*H⌉₊ + 2
  have hh : 1 < h := by unfold h; omega
  have hcast : (h:ℝ) = (⌈K*H⌉₊:ℝ) + 2 := by simp [h]
  have hb : K*H + 2 ≤ h := by linarith [Nat.le_ceil (K*H)]
  have ht : (h:ℝ) ≤ (K+3)*H := by
    have ht' := Nat.ceil_lt_add_one (show 0 ≤ K*H by nlinarith)
    linarith
  have hs := interval_subset (s := s) (x := x) (H := H) (h := h)
    (by nlinarith) (fun p hm => ⟨(hp p hm).1,(hp p hm).2.1,(hp p hm).2.2.1⟩)
  have hw := weight (X := X) (H := (h:ℝ)) (C := 20) s hx (by exact_mod_cast hh)
    (by norm_num) hv (by linarith) (fun p hm => ⟨(hp p hm).1.pos,(hp p hm).2.2.2⟩)
    (prime_count hh hs (fun p hm => (hp p hm).1))
  refine hw.trans ?_
  calc
    _ ≤ (2*20/ν)*((K+3)*H) := mul_le_mul_of_nonneg_left ht (by positivity)
    _ = _ := by ring

/-- The three corner ranges need not be disjoint. -/
theorem corners {s : Finset ℕ} {H X K ν : ℝ} (a : Fin 3 → ℝ)
    (hx : 1 < X) (hv : 0 < ν) (hK : 1 ≤ K) (hH : 1 ≤ H)
    (hl : X ^ ν ≤ K * H)
    (hp : ∀ p ∈ s, p.Prime ∧ (p:ℝ) ≤ X^2 ∧ ∃ j, a j ≤ p ∧ (p:ℝ) ≤ a j + H) :
    ∑ p ∈ s, Real.log (p:ℝ) ≤ 3*((40*(K+3)/ν)*H) := by
  let f (p : ℕ) (j : Fin 3) := if a j ≤ p ∧ (p:ℝ) ≤ a j + H then Real.log p else 0
  calc
    _ ≤ ∑ p ∈ s, ∑ j, f p j := by
      apply sum_le_sum
      intro p hm
      obtain ⟨hpr,_,j,hj⟩ := hp p hm
      have hn : 0 ≤ Real.log (p:ℝ) := Real.log_nonneg (by exact_mod_cast hpr.one_le)
      have h : ∀ i ∈ (univ : Finset (Fin 3)), 0 ≤ f p i := by
        intros; unfold f; split <;> simp [hn]
      simpa [f,hj] using single_le_sum h (mem_univ j)
    _ ≤ ∑ _j : Fin 3, (40*(K+3)/ν)*H := by
      rw [sum_comm]
      apply sum_le_sum
      intro j _
      unfold f
      rw [← sum_filter]
      apply rows_sieve (x := a j) hx hv hK hH hl
      intro p hm
      obtain ⟨hs,h1,h2⟩ := mem_filter.mp hm
      exact ⟨(hp p hs).1,h1,h2,(hp p hs).2.1⟩
    _ = _ := by simp [nsmul_eq_mul]

#print axioms rows_sieve
#print axioms corners
#print axioms weight
#print axioms log_G
#print axioms invert
#print axioms main_form
#print axioms pair_bound
#print axioms square_bound
#print axioms prime_count
end OrbSieve30

