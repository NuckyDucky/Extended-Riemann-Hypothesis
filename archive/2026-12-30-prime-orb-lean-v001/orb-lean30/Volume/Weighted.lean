import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Tactic.IntervalCases
import Mathlib.Data.Nat.Prime.Int
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

noncomputable section
namespace Orb30.Weighted
open Finset Real

variable {S : Finset ℕ} {p : ℕ}

lemma nat_sep (hs : ∀ q ∈ S, Nat.Prime q) (hp : p ∈ S) (f g : ℕ → ℕ)
    (h : ∑ q ∈ S, (f q : ℝ) * log q = ∑ q ∈ S, (g q : ℝ) * log q) : f p = g p := by
  let prod (a : ℕ → ℕ) := ∏ q ∈ S, q ^ a q
  have hn (a : ℕ → ℕ) (q : ℕ) (hq : q ∈ S) : q ^ a q ≠ 0 :=
    pow_ne_zero _ (hs q hq).ne_zero
  have pos (a : ℕ → ℕ) : 0 < (prod a : ℝ) := by
    exact_mod_cast Nat.pos_of_ne_zero (prod_ne_zero_iff.mpr (hn a))
  have lg (a : ℕ → ℕ) : log (prod a : ℝ) = ∑ q ∈ S, (a q : ℝ) * log q := by
    unfold prod
    rw [Nat.cast_prod, log_prod (by intro q hq; exact_mod_cast hn a q hq)]
    simp only [Nat.cast_pow, log_pow]
  have he : prod f = prod g := by
    exact_mod_cast log_injOn_pos (Set.mem_Ioi.mpr (pos f)) (Set.mem_Ioi.mpr (pos g))
      ((lg f).trans (h.trans (lg g).symm))
  have fa (a : ℕ → ℕ) : (prod a).factorization p = a p := by
    unfold prod
    rw [Nat.factorization_prod_apply (hn a), sum_eq_single_of_mem p hp]
    · exact Nat.factorization_pow_self (hs p hp)
    intro q hq hne
    simp [(hs q hq).factorization_pow, Ne.symm hne]
  rw [← fa f, he, fa]

lemma int_sep (hs : ∀ q ∈ S, Nat.Prime q) (hp : p ∈ S) (f : ℕ → ℤ)
    (h : ∑ q ∈ S, (f q : ℝ) * log q = 0) : f p = 0 := by
  have e := nat_sep hs hp (fun q => (f q).toNat) (fun q => (-f q).toNat) (by
    rw [← sub_eq_zero, ← sum_sub_distrib, ← h]
    apply sum_congr rfl
    intro q _
    rw [← sub_mul]
    congr 1
    exact_mod_cast (show ((f q).toNat : ℤ) - ((-f q).toNat : ℤ) = f q by omega))
  omega

theorem rational_sep (hs : ∀ q ∈ S, Nat.Prime q) (hp : p ∈ S) (f : ℕ → ℚ)
    (h : ∑ q ∈ S, (f q : ℝ) * log q = 0) : f p = 0 := by
  let D := ∏ q ∈ S, (f q).den
  have hn : D ≠ 0 := prod_ne_zero_iff.mpr fun q _ => (f q).den_ne_zero
  let g (q : ℕ) : ℤ := (D / (f q).den : ℕ) * (f q).num
  have hg (q : ℕ) (hq : q ∈ S) : (g q : ℚ) = D * f q := by
    have hd : (f q).den ∣ D := dvd_prod_of_mem (fun x => (f x).den) hq
    have hd' : ((D / (f q).den : ℕ) : ℚ) * (f q).den = D := by
      exact_mod_cast Nat.div_mul_cancel hd
    unfold g
    rw [Int.cast_mul, Int.cast_natCast]
    have e := (div_eq_iff (show ((f q).den : ℚ) ≠ 0 by exact_mod_cast (f q).den_ne_zero)).mp (f q).num_div_den
    rw [← hd', mul_assoc, e, mul_comm (f q)]
  have z := int_sep hs hp g (by
    calc
      _ = (D : ℝ) * ∑ q ∈ S, (f q : ℝ) * log q := by
        rw [mul_sum]
        apply sum_congr rfl
        intro q hq
        rw [← mul_assoc]
        congr 1
        exact_mod_cast hg q hq
      _ = 0 := by rw [h, mul_zero])
  have eq := hg p hp
  rw [z, Int.cast_zero] at eq
  exact (mul_eq_zero.mp eq.symm).resolve_left (by exact_mod_cast hn)

#print axioms rational_sep


def primes (a d : ℕ) := (range d).filter fun q => Nat.Prime q ∧ q ≠ 23 ∧ a < 2*q
def active (p k : ℕ) : Prop := p ≤ k ∧ k < 2*p
instance (p k : ℕ) : Decidable (active p k) := by unfold active; infer_instance
def Z (S : Finset ℕ) (m : ℕ → ℤ) (k : ℕ) :=
  ∑ p ∈ S, ((if active p k then m p else 0 : ℤ) : ℝ) * log p
def σ (S : Finset ℕ) (m : ℕ → ℤ) (k : ℕ) : ℤ :=
  if Z S m k = 0 then 0 else if 0 < Z S m k then 1 else -1

lemma sign_nonzero (hs : ∀ q ∈ S, Nat.Prime q) (hp : p ∈ S) (m : ℕ → ℤ)
    (hm : m p ≠ 0) {k : ℕ} (hk : active p k) :
    σ S m k = 1 ∨ σ S m k = -1 := by
  have hn : Z S m k ≠ 0 := by
    intro h
    have e := int_sep hs hp (fun q => if active q k then m q else 0) h
    exact hm (by simpa [hk] using e)
  rw [σ, ite_eq_right hn]
  split <;> simp

lemma sign_stable (hs : ∀ q ∈ S, Nat.Prime q) (m : ℕ → ℤ)
    {j : ℕ} (hj : 1 ≤ j) (hn : ¬ Nat.Prime j) (ht : ∀ q, Nat.Prime q → j ≠ 2*q) :
    σ S m j = σ S m (j-1) := by
  have h : Z S m j = Z S m (j-1) := by
    apply sum_congr rfl
    intro q hq
    have h1 : j ≠ q := fun e => hn (e.symm ▸ hs q hq)
    have h2 := ht q (hs q hq)
    have he : active q j ↔ active q (j-1) := by unfold active; omega
    simp only [he]
  unfold σ
  rw [h]

def volume (a d : ℕ) (m : ℕ → ℤ) (f : ℕ → ℚ) :=
  ∑ k ∈ Ico a d, ((f k - f (k+1) : ℚ) : ℝ) * |Z (primes a d) m k|

def coeff (a d : ℕ) (m : ℕ → ℤ) (f : ℕ → ℚ) (p : ℕ) : ℚ :=
  ∑ k ∈ Ico (max a p) (min d (2*p)),
    ((m p * σ (primes a d) m k : ℤ) : ℚ) * (f k - f (k+1))

theorem expansion (a d : ℕ) (m : ℕ → ℤ) (f : ℕ → ℚ) :
    volume a d m f = ∑ p ∈ primes a d, (coeff a d m f p : ℝ) * log p := by
  let S := primes a d
  have he (k : ℕ) : |Z S m k| = (σ S m k : ℝ) * Z S m k := by
    unfold σ
    split
    · rename_i e; rw [e]; simp
    split
    · rename_i hz; simp [abs_of_pos hz]
    · rename_i hz; simp [abs_of_nonpos (le_of_not_gt hz)]
  unfold volume
  change (∑ k ∈ Ico a d, _ * |Z S m k|) = _
  simp_rw [he, Z, mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro q _
  have hfilter : (Ico a d).filter (active q) = Ico (max a q) (min d (2*q)) := by
    ext k
    simp only [mem_filter, mem_Ico, active]; omega
  rw [coeff, ← hfilter, Rat.cast_sum, sum_mul, sum_filter]
  apply sum_congr rfl
  intro k _
  by_cases e : active q k
  · simp only [ite_eq_left e, Rat.cast_mul, Rat.cast_intCast, Int.cast_mul]
    unfold S
    ring
  · simp [e]

theorem coefficient_equality {a d : ℕ} (hp : p ∈ primes a d)
    {m n : ℕ → ℤ} {f : ℕ → ℚ} (he : volume a d m f = volume a d n f) :
    coeff a d m f p = coeff a d n f p := by
  rw [expansion, expansion] at he
  apply sub_eq_zero.mp
  refine rational_sep (fun q hq => (mem_filter.mp hq).2.1) hp
    (fun q => coeff a d m f q - coeff a d n f q) ?_
  simp_rw [Rat.cast_sub, sub_mul, sum_sub_distrib]
  exact sub_eq_zero.mpr he

#print axioms sign_nonzero
#print axioms sign_stable
#print axioms expansion
#print axioms coefficient_equality



/-- Rational multiples of p with denominator coprime to p. -/
def vanishes (p : ℕ) (x : ℚ) := ∃ d n : ℤ, ¬ (p : ℤ) ∣ d ∧ d * x = (p : ℚ) * n

lemma vanishes.sub {x y : ℚ} (hp : p.Prime) (hx : vanishes p x) (hy : vanishes p y) :
    vanishes p (x-y) := by
  obtain ⟨a,b,ha,hb⟩ := hx
  obtain ⟨c,d,hc,hd⟩ := hy
  refine ⟨a*c,c*b-a*d, fun e => ((Nat.prime_iff_prime_int.mp hp).dvd_or_dvd e).elim ha hc, ?_⟩
  push_cast
  linear_combination (c:ℚ)*hb - (a:ℚ)*hd

lemma vanishes.scale {x : ℚ} (hx : vanishes p x) (m : ℤ) : vanishes p (m * x) := by
  obtain ⟨a,b,ha,hb⟩ := hx
  refine ⟨a,m*b,ha,?_⟩
  rw [Int.cast_mul]
  linear_combination (m:ℚ)*hb

lemma vanishes.sum {f : ℕ → ℚ} (hp : p.Prime) (h : ∀ k ∈ S, vanishes p (f k)) :
    vanishes p (∑ k ∈ S, f k) := by
  induction S using Finset.induction_on with
  | empty => exact ⟨1,0,(Nat.prime_iff_prime_int.mp hp).not_dvd_one, by simp⟩
  | @insert i s hi ih =>
    rw [sum_insert hi]
    have ha := h i (mem_insert_self ..)
    have hb := ih (fun k hk => h k (mem_insert_of_mem hk))
    simpa using vanishes.sub hp ha (hb.scale (-1))

lemma vanishes.dvd {m : ℤ} (hp : p.Prime) (h : vanishes p m) : (p : ℤ) ∣ m := by
  obtain ⟨a,b,ha,hb⟩ := h
  have he : a * m = (p : ℤ) * b := by exact_mod_cast hb
  exact ((Nat.prime_iff_prime_int.mp hp).dvd_or_dvd (show (p:ℤ) ∣ a*m from ⟨b,he⟩)).resolve_left ha

def Φ (j : ℕ) : ℚ := 2/j - 4/(3*(j:ℚ)^2)

lemma middle (hp : p.Prime) {j : ℕ} (h1 : p < j) (h2 : j < 2*p) :
    vanishes p (3*(p:ℚ)^2*Φ j) := by
  have hj : ¬ p ∣ j := by
    rintro ⟨k,rfl⟩
    by_cases h : k ≤ 1
    · exact h1.not_ge (by simpa using Nat.mul_le_mul_left p h)
    · exact h2.not_ge (by rw [mul_comm 2]; exact Nat.mul_le_mul_left p (by omega))
  have hj' : ¬ (p:ℤ) ∣ (j:ℤ) := by exact_mod_cast hj
  refine ⟨(j:ℤ)^2,(p:ℤ)*(6*j-4),fun h => hj' ((Nat.prime_iff_prime_int.mp hp).dvd_of_dvd_pow h),?_⟩
  have hj0 : 0 < (j:ℚ) := by exact_mod_cast (hp.pos.trans h1)
  unfold Φ
  push_cast
  field_simp
  ring

lemma boundary (hp : p.Prime) {j : ℕ} (h1 : p ≤ j) (h2 : j ≤ 2*p) :
    vanishes p (3*(p:ℚ)^2*Φ j - ((if j = p then -4 else 0) + (if j = 2*p then -1 else 0))) := by
  have h0 : 0 < (p:ℚ) := by exact_mod_cast hp.pos
  have hp0 := hp.pos
  rcases h1.eq_or_lt with he|hl
  · subst j
    refine ⟨1,6,(Nat.prime_iff_prime_int.mp hp).not_dvd_one,?_⟩
    simp [Φ, show p ≠ 2*p by omega]
    field_simp
    ring
  rcases h2.eq_or_lt with rfl|hr
  · refine ⟨1,3,(Nat.prime_iff_prime_int.mp hp).not_dvd_one,?_⟩
    simp [Φ, show 2*p ≠ p by omega]
    field_simp
    ring
  simpa [hl.ne',hr.ne] using middle hp hl hr

#print axioms boundary

def ends (a d p : ℕ) (m : ℕ → ℤ) : ℤ :=
  (if a ≤ p then -4 * (m p * σ (primes a d) m p) else 0) +
  (if 2*p ≤ d then m p * σ (primes a d) m (2*p-1) else 0)

theorem residue {a d : ℕ} (hp : p ∈ primes a d) (m : ℕ → ℤ) :
    vanishes p (3*(p:ℚ)^2 * coeff a d m Φ p - (ends a d p m : ℚ)) := by
  obtain ⟨hd,hq,_,ha⟩ := mem_filter.mp hp
  have hd' := mem_range.mp hd
  have hp0 := hq.pos
  let A := Ico (max a p) (min d (2*p))
  let b (k : ℕ) := ((m p * σ (primes a d) m k : ℤ) : ℚ)
  let e (k : ℕ) := (if p = k then -4 * b k else 0) + (if 2*p-1 = k then b k else 0)
  have he : (ends a d p m : ℚ) = ∑ k ∈ A, e k := by
    unfold e ends
    rw [sum_add_distrib, sum_ite_eq, sum_ite_eq]
    have e1 : p ∈ A ↔ a ≤ p := by unfold A; rw [mem_Ico]; omega
    have e2 : 2*p-1 ∈ A ↔ 2*p ≤ d := by unfold A; rw [mem_Ico]; omega
    simp [b, e1, e2, apply_ite (Int.cast : ℤ → ℚ)]
  rw [he, coeff, mul_sum, ← sum_sub_distrib]
  apply vanishes.sum hq
  intro k hk
  obtain ⟨h1,h2⟩ := mem_Ico.mp hk
  have h := (vanishes.sub hq (boundary hq (j:=k) (by omega) (by omega))
    (boundary hq (j:=k+1) (by omega) (by omega))).scale (m p * σ (primes a d) m k)
  have n1 : k+1 ≠ p := by omega
  have n2 : k ≠ 2*p := by omega
  have e1 : k+1 = 2*p ↔ 2*p-1 = k := by omega
  simp only [n1,n2, e1, ite_false, show k = p ↔ p = k from eq_comm] at h
  unfold e b
  convert h using 1
  split_ifs <;> ring

theorem endpoint_congruence {a d : ℕ} (hp : p ∈ primes a d) {m n : ℕ → ℤ}
    (he : volume a d m Φ = volume a d n Φ) :
    (p:ℤ) ∣ ends a d p m - ends a d p n := by
  have hq := (mem_filter.mp hp).2.1
  have h := vanishes.sub hq (residue hp n) (residue hp m)
  rw [coefficient_equality hp he, sub_sub_sub_cancel_left] at h
  apply vanishes.dvd hq
  rwa [Int.cast_sub]

#print axioms residue
#print axioms endpoint_congruence

def mark (t : ℤ) := t = 0 ∨ t = 1 ∨ t = -2

lemma ends_bounds {a d : ℕ} (hp : p ∈ primes a d) (hedge : a ≤ p ∨ 2*p ≤ d)
    {m : ℕ → ℤ} (hm : mark (m p)) :
    let w : ℤ := if a ≤ p then 4 else 1
    let t : ℤ := if a ≤ p ∧ 2*p ≤ d then 1 else 0
    (m p = 0 ∧ |ends a d p m| = 0) ∨
    (m p = 1 ∧ w-t ≤ |ends a d p m| ∧ |ends a d p m| ≤ w+t) ∨
    (m p = -2 ∧ 2*(w-t) ≤ |ends a d p m| ∧ |ends a d p m| ≤ 2*(w+t)) := by
  have hq := (mem_filter.mp hp).2.1.pos
  have hs : ∀ q ∈ primes a d, Nat.Prime q := fun q h => (mem_filter.mp h).2.1
  by_cases hz : m p = 0
  · left; simp [ends,hz]
  have hl := sign_nonzero hs hp m hz (k:=p) (by unfold active; omega)
  have hr := sign_nonzero hs hp m hz (k:=2*p-1) (by unfold active; omega)
  rcases hm with h|h|h
  · contradiction
  all_goals
    rcases hl with hl|hl <;> rcases hr with hr|hr <;> simp only [ends, h, hl, hr]
    all_goals split_ifs <;> norm_num <;> omega

theorem read_endpoint {a d : ℕ} (hp : p ∈ primes a d) (h20 : 20 < p)
    (hedge : a ≤ p ∨ 2*p ≤ d) {m n : ℕ → ℤ} (hm : mark (m p)) (hn : mark (n p))
    (he : volume a d m Φ = volume a d n Φ) : m p = n p := by
  have h1 := ends_bounds hp hedge hm
  have h2 := ends_bounds hp hedge hn
  have hd := endpoint_congruence hp he
  have hb : |ends a d p m - ends a d p n| < (p:ℤ) := by
    apply lt_of_le_of_lt (abs_sub _ _)
    dsimp at h1 h2
    split_ifs at h1 h2 <;> omega
  have e : ends a d p m - ends a d p n = 0 := by
    by_contra h
    exact hb.not_ge (Int.le_of_dvd (abs_pos.mpr h) (by
                                                    rcases le_total 0 (ends a d p m - ends a d p n) with h1|h1
                                                    · rwa [abs_of_nonneg h1]
                                                    · rw [abs_of_nonpos h1]; exact dvd_neg.mpr hd))
  rw [sub_eq_zero.mp e] at h1
  dsimp at h1 h2
  split_ifs at h1 h2 <;> omega

#print axioms read_endpoint




variable {l r j : ℕ}

/-- Endpoint-extended finite difference. -/
def δ (h : ℕ → ℤ) (l r j : ℕ) := (if j = r then 0 else h j) - (if j = l then 0 else h (j-1))

lemma parts (h : ℕ → ℤ) (f : ℕ → ℚ) (hlr : l < r) :
    ∑ k ∈ Ico l r, (h k:ℚ)*(f k-f (k+1)) =
      ∑ k ∈ Ico l (r+1), (δ h l r k : ℚ) * f k := by
  simp only [δ,Int.cast_sub,sub_mul,mul_sub,sum_sub_distrib]
  congr 1
  · rw [sum_Ico_succ_top hlr.le]
    simp only [ite_true,Int.cast_zero,zero_mul,add_zero]
    apply sum_congr rfl
    intro k hk
    simp [(mem_Ico.mp hk).2.ne]
  · rw [sum_eq_sum_Ico_succ_bot (by omega : l < r+1)]
    simp only [ite_true,Int.cast_zero,zero_mul,zero_add]
    rw [← sum_Ico_add']
    apply sum_congr rfl
    intro k hk
    have e := (mem_Ico.mp hk).1
    simp [show k+1 ≠ l by omega]

lemma cancel_sq {a m : ℤ} (hp : p.Prime) (ha : ¬ (p:ℤ) ∣ a)
    (h : (p:ℤ)^2 ∣ a*m) : (p:ℤ)^2 ∣ m := by
  have pr := Nat.prime_iff_prime_int.mp hp
  rw [pow_two] at h ⊢
  obtain ⟨b,hb⟩ := h
  obtain ⟨k,hk⟩ := (pr.dvd_or_dvd (show (p:ℤ) ∣ a*m from ⟨p*b,by rw [hb,mul_assoc]⟩)).resolve_left ha
  rw [hk, mul_left_comm, mul_assoc (p:ℤ) (p:ℤ)] at hb
  have h' := mul_left_cancel₀ pr.ne_zero hb
  obtain ⟨t,ht⟩ := (pr.dvd_or_dvd (show (p:ℤ) ∣ a*k from ⟨b,h'⟩)).resolve_left ha
  exact ⟨t,by rw [hk,ht,mul_assoc]⟩

lemma int_residue (hp : p.Prime) {m : ℤ} (h : vanishes p ((m:ℚ)/p)) : (p:ℤ)^2 ∣ m := by
  obtain ⟨a,n,ha,he⟩ := h
  have h0 : (p:ℚ) ≠ 0 := by exact_mod_cast hp.ne_zero
  rw [← mul_div_assoc,div_eq_iff h0] at he
  apply cancel_sq hp ha
  refine ⟨n,?_⟩
  have ht : (a:ℚ)*m = (p:ℚ)^2*n := by rw [he]; ring
  exact_mod_cast ht

lemma interior_vanish (hp : p.Prime) (h : ¬ p ∣ j) :
    vanishes p (3*(p:ℚ)*Φ j) := by
  have hj : ¬ (p:ℤ) ∣ (j:ℤ) := by exact_mod_cast h
  have hj0 : (j:ℚ) ≠ 0 := by exact_mod_cast (show j ≠ 0 from fun e => h (e ▸ dvd_zero p))
  refine ⟨(j:ℤ)^2,6*(j:ℤ)-4,fun e => hj ((Nat.prime_iff_prime_int.mp hp).dvd_of_dvd_pow e),?_⟩
  unfold Φ
  push_cast
  field_simp
  ring

lemma isolated (hp : p.Prime) (hj : j ∈ S) (b : ℕ → ℤ)
    (h : ∑ k ∈ S, (b k:ℚ)*Φ k = 0)
    (only : ∀ k ∈ S, k ≠ j → p ∣ k → b k = 0) :
    vanishes p ((b j:ℚ) * (3*p*Φ j)) := by
  have ha : vanishes p (∑ k ∈ S.erase j, (b k:ℚ) * (3*p*Φ k)) := by
    apply vanishes.sum hp
    intro k hk
    obtain ⟨hne,hm⟩ := mem_erase.mp hk
    by_cases hd : p ∣ k
    · exact ⟨1,0,(Nat.prime_iff_prime_int.mp hp).not_dvd_one,by simp [only k hm hne hd]⟩
    exact (interior_vanish hp hd).scale (b k)
  have he : ∑ k ∈ S, (b k:ℚ)*(3*p*Φ k) = 0 := by
    calc
      _ = (3*(p:ℚ))* ∑ k ∈ S, (b k:ℚ)*Φ k := by
        rw [mul_sum]
        apply sum_congr rfl
        intros; ring
      _ = 0 := by rw [h,mul_zero]
  rw [← add_sum_erase _ _ hj] at he
  rw [eq_neg_of_add_eq_zero_left he]
  simpa using ha.scale (-1)

#print axioms parts
#print axioms isolated
#print axioms int_residue

lemma small_dvd {z a : ℤ} (ha : a ∣ z) (hb : |z| < a) : z = 0 := by
  by_contra hz
  apply hb.not_ge
  apply Int.le_of_dvd (abs_pos.mpr hz)
  rcases le_total 0 z with h|h
  · rwa [abs_of_nonneg h]
  · rw [abs_of_nonpos h]
    exact dvd_neg.mpr ha

lemma isolated_zero (hp : p.Prime) (h3 : 3 ≤ p) {z : ℤ} (hz : |z| ≤ 6)
    (hj : j = p ∨ j = 2*p) (hv : vanishes p ((z:ℚ) * (3*p*Φ j))) : z = 0 := by
  have hp0 : (p:ℚ) ≠ 0 := by exact_mod_cast hp.ne_zero
  have h9 : (9:ℤ) ≤ (p:ℤ)^2 := by nlinarith [show 3 ≤ (p:ℤ) by omega]
  have hv' : ∃ c : ℤ, (¬ (p:ℤ) ∣ c) ∧ (p:ℤ)^2 ∣ c*z := by
    rcases hj with he|he <;> subst j
    · refine ⟨6*(p:ℤ)-4,?_,int_residue hp ?_⟩
      · intro h
        have hd : (p:ℤ) ∣ 4 := by
          have he := dvd_sub (show (p:ℤ) ∣ 6*(p:ℤ) from dvd_mul_left _ _) h
          simpa using he
        have h2 : (p:ℤ) ∣ 2 := (Nat.prime_iff_prime_int.mp hp).dvd_of_dvd_pow (n:=2) (by norm_num; exact hd)
        have := Int.le_of_dvd (by decide : (0:ℤ) < 2) h2
        omega
      · convert hv using 1
        unfold Φ
        push_cast
        field_simp
        ring
    · refine ⟨3*(p:ℤ)-1,?_,int_residue hp ?_⟩
      · intro h
        apply (Nat.prime_iff_prime_int.mp hp).not_dvd_one
        simpa using dvd_sub (show (p:ℤ) ∣ 3*(p:ℤ) from dvd_mul_left _ _) h
      · convert hv using 1
        unfold Φ
        push_cast
        field_simp
        ring
  obtain ⟨c,hc,he⟩ := hv'
  exact small_dvd (cancel_sq hp hc he) (by omega)

def restricted (l r : ℕ) (h : ℕ → ℤ) :=
  ∀ j, l < j → j < r → h j ≠ h (j-1) → Nat.Prime j ∨ ∃ q, Nat.Prime q ∧ j = 2*q

lemma no_three (hp : p.Prime) (h3 : 3 ≤ p) : ¬ Nat.Prime (3*p) ∧ ¬ ∃ q, Nat.Prime q ∧ 3*p = 2*q := by
  have hp2 := hp.two_le
  constructor
  · intro h
    have e := (Nat.prime_dvd_prime_iff_eq hp h).mp (dvd_mul_left _ _)
    omega
  · rintro ⟨q,hq,he⟩
    have hd : 3 ∣ 2*q := by rw [← he]; exact dvd_mul_right _ _
    have eq := (Nat.prime_dvd_prime_iff_eq Nat.prime_three hq).mp
      ((Nat.prime_three.dvd_mul.mp hd).resolve_left (by decide))
    omega

lemma change_forced (hl : 4 ≤ l) (hr : r ≤ 2*l) (h : ℕ → ℤ)
    (hb : ∀ i ∈ Ico l r, |h i| ≤ 3) (hc : restricted l r h)
    (hz : ∑ k ∈ Ico l r, (h k:ℚ)*(Φ k-Φ (k+1)) = 0)
    (hj : l < j) (hk : j < r) (hne : h j ≠ h (j-1)) :
    ∃ q, Nat.Prime q ∧ j = 2*q ∧ r = 3*q := by
  rw [parts h Φ (lt_trans hj hk)] at hz
  have hd : δ h l r j = h j - h (j-1) := by simp [δ,hk.ne,hj.ne']
  have bound : |δ h l r j| ≤ 6 := by
    rw [hd]
    exact (abs_sub _ _).trans (show _ ≤ (3:ℤ)+3 from add_le_add (hb j (mem_Ico.mpr (by omega)))
      (hb (j-1) (mem_Ico.mpr (by omega))))
  have force (q : ℕ) (hq : q.Prime) (h3 : 3 ≤ q) (he : j = q ∨ j = 2*q)
      (only : ∀ k ∈ Ico l (r+1), k ≠ j → q ∣ k → δ h l r k = 0) : False := by
    have heq := isolated_zero hq h3 bound he
      (isolated hq (mem_Ico.mpr (by omega : l ≤ j ∧ j < r+1)) (δ h l r) hz only)
    exact hne (sub_eq_zero.mp (hd.symm.trans heq))
  rcases hc j hj hk hne with hpr | ⟨q,hq,hj'⟩
  · exfalso
    apply force j hpr (by omega) (.inl rfl)
    intro k hm hneq hdiv
    obtain ⟨h1,h2⟩ := mem_Ico.mp hm
    obtain ⟨t,ht⟩ := hdiv
    by_cases ht2 : 2 ≤ t
    · have := Nat.mul_le_mul_left j ht2
      omega
    have : t = 0 ∨ t = 1 := by omega
    rcases this with rfl|rfl <;> simp at ht <;> omega
  refine ⟨q,hq,hj',?_⟩
  by_contra hn
  apply force q hq (by omega) (.inr hj')
  intro k hm hneq hdiv
  obtain ⟨h1,h2⟩ := mem_Ico.mp hm
  obtain ⟨t,ht⟩ := hdiv
  have kt : t = 3 := by
    by_cases h4 : 4 ≤ t
    · have := Nat.mul_le_mul_left q h4
      omega
    by_cases hle : t ≤ 1
    · have := Nat.mul_le_mul_left q hle
      omega
    have ht2 : t ≠ 2 := by intro e; rw [e] at ht; omega
    omega
  have e : k = 3*q := by rw [ht,kt,mul_comm]
  rw [e]
  have he : h (3*q) = h (3*q-1) := by
    by_contra hdiff
    exact (hc _ (by omega) (by omega) hdiff).elim
      (no_three hq (by omega)).1 (no_three hq (by omega)).2
  simp [δ, show 3*q ≠ r by omega, show 3*q ≠ l by omega,he]

#print axioms isolated_zero
#print axioms change_forced



set_option maxHeartbeats 1200000 in
lemma exceptional_arith (hp : p.Prime) (h3 : 3 ≤ p) {a b : ℤ}
    (ha : |a| ≤ 3) (hb : |b| ≤ 3) (ha0 : a ≠ 0) (hb0 : b ≠ 0)
    (hd : (p:ℤ)^2 ∣ (9-27*(p:ℤ))*a+(9*(p:ℤ)-5)*b) : False := by
  have hl : (p:ℤ) ∣ 9*a-5*b := by
    obtain ⟨k,hk⟩ := hd
    refine ⟨(p:ℤ)*k + 27*a - 9*b,?_⟩
    linear_combination hk
  have ha' := abs_le.mp ha
  have hb' := abs_le.mp hb
  have ht : p ≤ 42 := by
    by_contra h
    have := small_dvd hl (abs_lt.mpr (by omega))
    clear hl hd
    omega
  have h4 : p ≠ 4 := by intro e; subst p; exact (by decide : ¬Nat.Prime 4) hp
  have h14 : p ≠ 14 := by intro e; subst p; exact (by decide : ¬Nat.Prime 14) hp
  have tab : ∀ i : Fin 43, 3 ≤ i.val → i.val ≠ 4 → i.val ≠ 14 →
      ∀ x y : Fin 7, (x.val:ℤ)-3 ≠ 0 → (y.val:ℤ)-3 ≠ 0 →
        ¬ (i.val:ℤ)^2 ∣ (9-27*(i.val:ℤ))*((x.val:ℤ)-3)+(9*(i.val:ℤ)-5)*((y.val:ℤ)-3) := by
    decide +kernel
  have test := tab ⟨p,by omega⟩ h3 h4 h14 ⟨(a+3).toNat,by omega⟩ ⟨(b+3).toNat,by omega⟩
  dsimp only at test
  rw [show ((a+3).toNat:ℤ)-3 = a by omega,show ((b+3).toNat:ℤ)-3 = b by omega] at test
  exact test ha0 hb0 hd

lemma exceptional (hp : p.Prime) (h3 : 3 ≤ p) (hl : p < l) (hu : l < 2*p)
    {a b : ℤ} (ha : |a| ≤ 3) (hb : |b| ≤ 3) (ha0 : a ≠ 0) (hb0 : b ≠ 0)
    (he : (a:ℚ)*(Φ l-Φ (2*p)) + b*(Φ (2*p)-Φ (3*p)) = 0) : False := by
  have hp0 : (p:ℚ) ≠ 0 := by exact_mod_cast hp.ne_zero
  have hl0 : (l:ℚ) ≠ 0 := by exact_mod_cast (hp.pos.trans hl).ne'
  have hn : ¬ p ∣ l := by
    rintro ⟨k,rfl⟩
    by_cases h : k ≤ 1
    · exact hl.not_ge (by simpa using Nat.mul_le_mul_left p h)
    · exact hu.not_ge (by rw [mul_comm 2]; exact Nat.mul_le_mul_left p (by omega))
  apply exceptional_arith hp h3 ha hb ha0 hb0
  apply int_residue hp
  have hv := (interior_vanish hp hn).scale (-9*a)
  convert hv using 1
  have e : (a:ℚ)*Φ l = a*Φ (2*p) - b*(Φ (2*p)-Φ (3*p)) := by linarith
  push_cast
  rw [show (-9*(a:ℚ))*(3*p*Φ l) = (-27*p)*(a*Φ l) by ring, e]
  unfold Φ
  push_cast
  field_simp
  ring

lemma plateau {u v : ℕ} (h : ℕ → ℤ) (huv : u < v)
    (hf : ∀ k, u < k → k < v → h k = h (k-1)) :
    ∑ k ∈ Ico u v, (h k:ℚ)*(Φ k-Φ (k+1)) = (h u:ℚ)*(Φ u-Φ v) := by
  have eq (k : ℕ) (hk : u ≤ k) (hk' : k < v) : h k = h u := by
    induction k, hk using Nat.le_induction with
    | base => rfl
    | succ k hk ih => rw [hf _ (by omega) hk', Nat.add_sub_cancel, ih (by omega)]
  calc
    _ = -(h u:ℚ) * ∑ k ∈ Ico u v, (Φ (k+1)-Φ k) := by
      rw [mul_sum]
      apply sum_congr rfl
      intro k hk
      rw [eq k (mem_Ico.mp hk).1 (mem_Ico.mp hk).2]
      ring
    _ = _ := by rw [sum_Ico_sub Φ huv.le]; ring

#print axioms exceptional
#print axioms plateau


set_option maxHeartbeats 950000 in
lemma base_cases (hl : 2 ≤ l) (h4 : l < 4) (hlr : l < r) (hr : r ≤ 2*l) (h : ℕ → ℤ)
    (hb : ∀ i ∈ Ico l r, |h i| ≤ 3) (hne : h l ≠ 0)
    (hz : ∑ k ∈ Ico l r, (h k:ℚ)*(Φ k-Φ (k+1)) = 0) : False := by
  interval_cases l <;> interval_cases r
  · have h2 := hb 2 (mem_Ico.mpr (by decide))
    rw [sum_Ico_succ_top (by decide : 2 ≤ 2)] at hz
    norm_num [Φ] at hz
    exact hne hz
  · have h2 := hb 2 (mem_Ico.mpr (by decide))
    have h3 := hb 3 (mem_Ico.mpr (by decide))
    rw [sum_Ico_succ_top (by decide : 2 ≤ 3),
        sum_Ico_succ_top (by decide : 2 ≤ 2)] at hz
    norm_num [Φ] at hz
    have he : 400*(h 2:ℚ) + 275*(h 3:ℚ) = 0 := by linear_combination 2700 * hz
    have he' : 400*h 2 + 275*h 3 = 0 := by exact_mod_cast he
    simp only [abs_le] at *
    omega
  · have h3 := hb 3 (mem_Ico.mpr (by decide))
    rw [sum_Ico_succ_top (by decide : 3 ≤ 3)] at hz
    norm_num [Φ] at hz
    exact hne hz
  · have h3 := hb 3 (mem_Ico.mpr (by decide))
    have h4 := hb 4 (mem_Ico.mpr (by decide))
    rw [sum_Ico_succ_top (by decide : 3 ≤ 4),
        sum_Ico_succ_top (by decide : 3 ≤ 3)] at hz
    norm_num [Φ] at hz
    have he : 275*(h 3:ℚ) + 189*(h 4:ℚ) = 0 := by linear_combination 2700 * hz
    have he' : 275*h 3 + 189*h 4 = 0 := by exact_mod_cast he
    simp only [abs_le] at *
    omega
  · have h3 := hb 3 (mem_Ico.mpr (by decide))
    have h4 := hb 4 (mem_Ico.mpr (by decide))
    have h5 := hb 5 (mem_Ico.mpr (by decide))
    rw [sum_Ico_succ_top (by decide : 3 ≤ 5),
        sum_Ico_succ_top (by decide : 3 ≤ 4),
        sum_Ico_succ_top (by decide : 3 ≤ 3)] at hz
    norm_num [Φ] at hz
    have he : 275*(h 3:ℚ) + 189*(h 4:ℚ) + 136*(h 5:ℚ) = 0 := by linear_combination 2700 * hz
    have he' : 275*h 3 + 189*h 4 + 136*h 5 = 0 := by exact_mod_cast he
    simp only [abs_le] at *
    have tab : ∀ x y z : Fin 7, (x.val:ℤ)-3 ≠ 0 →
        275*((x.val:ℤ)-3)+189*((y.val:ℤ)-3)+136*((z.val:ℤ)-3) ≠ 0 := by decide +kernel
    have test := tab ⟨(h 3+3).toNat,by omega⟩ ⟨(h 4+3).toNat,by omega⟩ ⟨(h 5+3).toNat,by omega⟩
    dsimp only at test
    rw [show ((h 3+3).toNat:ℤ)-3 = h 3 by omega,
        show ((h 4+3).toNat:ℤ)-3 = h 4 by omega,show ((h 5+3).toNat:ℤ)-3 = h 5 by omega] at test
    exact test hne he'

lemma phi_diff (hl : 2 ≤ l) (hlr : l < r) : Φ l - Φ r ≠ 0 := by
  have h1 : 2 ≤ (l:ℚ) := by exact_mod_cast hl
  have h2 : (l:ℚ) < r := by exact_mod_cast hlr
  have h3 : 0 < (l:ℚ) := by linarith
  have h4 : 0 < (r:ℚ) := by linarith
  have h5 : 0 < 6*(l:ℚ)*r-4*(l+r) := by
    nlinarith [mul_le_mul_of_nonneg_right h1 h4.le, mul_lt_mul_of_pos_left h2 h3]
  have h6 := mul_pos (sub_pos.mpr h2) h5
  apply ne_of_gt
  unfold Φ
  field_simp
  linarith

/-- The weighted half of 16.1. We allow any integer of size at most three
with nonzero values, so that differences need no rescaling. -/
theorem jump (hl : 2 ≤ l) (hlr : l < r) (hr : r ≤ 2*l) (h : ℕ → ℤ)
    (hb : ∀ i ∈ Ico l r, |h i| ≤ 3) (hnz : ∀ i ∈ Ico l r, h i ≠ 0) (hc : restricted l r h) :
    ∑ k ∈ Ico l r, (h k:ℚ)*(Φ k-Φ (k+1)) ≠ 0 := by
  intro hz
  have hne := hnz l (mem_Ico.mpr ⟨le_rfl,hlr⟩)
  by_cases h4 : l < 4
  · exact base_cases hl h4 hlr hr h hb hne hz
  have force := fun {j : ℕ} => change_forced (j:=j) (by omega : 4 ≤ l) hr h hb hc hz
  by_cases ex : ∃ j, l < j ∧ j < r ∧ h j ≠ h (j-1)
  · obtain ⟨j,hj,hk,hd⟩ := ex
    obtain ⟨q,hq,he,hr'⟩ := force hj hk hd
    have stable (k : ℕ) (hkl : l < k) (hkr : k < r) (hkj : k ≠ j) : h k = h (k-1) := by
      by_contra hdiff
      obtain ⟨q',_,he',hr''⟩ := force hkl hkr hdiff
      omega
    rw [← sum_Ico_consecutive _ hj.le hk.le, plateau h hj (fun k a b => stable k a (by omega) b.ne),
      plateau h hk (fun k a b => stable k (by omega) b a.ne')] at hz
    have ha := hb l (mem_Ico.mpr ⟨le_rfl,hlr⟩)
    have hbb := hb j (mem_Ico.mpr ⟨hj.le,hk⟩)
    rw [he,hr'] at hz
    have hn2 := hnz j (mem_Ico.mpr ⟨hj.le,hk⟩)
    rw [he] at hbb hn2
    exact exceptional hq (by omega) (by omega : q < l) (by omega) ha hbb hne hn2 hz
  have hs (k : ℕ) (a : l < k) (b : k < r) : h k = h (k-1) := by
    by_contra hdiff
    exact ex ⟨k,a,b,hdiff⟩
  rw [plateau h hlr hs] at hz
  exact (mul_ne_zero (by exact_mod_cast hne : (h l:ℚ) ≠ 0) (phi_diff hl hlr)) hz

#print axioms jump


lemma distinct {m n s t : ℤ} (hm : mark m) (hn : mark n) (hne : m ≠ n)
    (hs : m = 0 ∨ s = 1 ∨ s = -1) (ht : n = 0 ∨ t = 1 ∨ t = -1) :
    |m*s-n*t| ≤ 3 ∧ m*s-n*t ≠ 0 := by
  rw [abs_le]
  rcases hm with rfl|rfl|rfl <;> rcases hn with rfl|rfl|rfl <;>
    norm_num at * <;> omega

theorem identify {a d : ℕ} (had : a < d) {m n : ℕ → ℤ}
    (hm : ∀ p ∈ primes a d, mark (m p)) (hn : ∀ p ∈ primes a d, mark (n p)) :
    volume a d m Φ = volume a d n Φ ↔ ∀ p ∈ primes a d, m p = n p := by
  constructor
  · intro he p hp
    by_contra hne
    have hs : ∀ q ∈ primes a d, Nat.Prime q := fun q h => (mem_filter.mp h).2.1
    have hq := (hs p hp).two_le
    have ha := (mem_filter.mp hp).2.2.2
    have hd := mem_range.mp (mem_filter.mp hp).1
    let l := max a p
    let r := min d (2*p)
    have hl : 2 ≤ l := by unfold l; omega
    have hlr : l < r := by unfold l r; omega
    have hr : r ≤ 2*l := by unfold l r; omega
    let h (k : ℕ) := m p * σ (primes a d) m k - n p * σ (primes a d) n k
    have ctrl (k : ℕ) (hk : k ∈ Ico l r) : |h k| ≤ 3 ∧ h k ≠ 0 := by
      have act : active p k := by
        unfold l r at hk
        rw [mem_Ico] at hk
        unfold active
        omega
      exact distinct (hm p hp) (hn p hp) hne
        (or_iff_not_imp_left.mpr fun h0 => sign_nonzero hs hp m h0 act)
        (or_iff_not_imp_left.mpr fun h0 => sign_nonzero hs hp n h0 act)
    have hc : restricted l r h := by
      intro j hj _ hdiff
      by_cases hpr : j.Prime
      · exact .inl hpr
      right
      by_contra hex
      have ht : ∀ q, Nat.Prime q → j ≠ 2*q := fun q hq' h' => hex ⟨q,hq',h'⟩
      apply hdiff
      unfold h
      rw [sign_stable hs m (j:=j) (by omega) hpr ht, sign_stable hs n (j:=j) (by omega) hpr ht]
    apply jump hl hlr hr h (fun i hi => (ctrl i hi).1) (fun i hi => (ctrl i hi).2) hc
    simp only [h, Int.cast_sub, sub_mul, sum_sub_distrib]
    exact sub_eq_zero.mpr (coefficient_equality hp he)
  · intro he
    apply sum_congr rfl
    intro k _
    have e : Z (primes a d) m k = Z (primes a d) n k := by
      apply sum_congr rfl
      intro p hp
      rw [he p hp]
    rw [e]

#print axioms identify

open MeasureTheory

/-- Truncate at the actual upper endpoint. Primes outside this finite range
cannot appear while exp u ≤ d. -/
def G (d : ℕ) (m : ℕ → ℤ) (u : ℝ) :=
  exp (-u/2) * ∑ p ∈ (range d).filter (fun q => Nat.Prime q ∧ q ≠ 23),
    ((if (p:ℝ) < exp u ∧ exp u ≤ 2*p then m p else 0 : ℤ) : ℝ) * log p

def W (u : ℝ) := 2 * exp (-u/2) - 8/3 * exp (-3*u/2)

def UW (a d : ℕ) (m : ℕ → ℤ) :=
  ∫ u in log (a:ℝ)..log (d:ℝ), W u * |G d m u|

lemma trace_cell {a d k : ℕ} (ha : 2 ≤ a) (hk : k ∈ Ico a d) (m : ℕ → ℤ)
    {u : ℝ} (hu : u ∈ Set.Ioc (log (k:ℝ)) (log ((k+1:ℕ):ℝ))) :
    G d m u = exp (-u/2)*Z (primes a d) m k := by
  have hk0 : 0 < k := by have := (mem_Ico.mp hk).1; omega
  have lo := (log_lt_iff_lt_exp (show 0 < (k:ℝ) by positivity)).mp hu.1
  have hi := (le_log_iff_exp_le (show 0 < ((k+1:ℕ):ℝ) by positivity)).mp hu.2
  have eq (p : ℕ) : ((p:ℝ) < exp u ∧ exp u ≤ 2*p) ↔ active p k := by
    constructor
    · rintro ⟨hl,hr⟩
      have h1 : p < k+1 := by exact_mod_cast lt_of_lt_of_le hl hi
      have h2 : k < 2*p := by exact_mod_cast lt_of_lt_of_le lo hr
      exact ⟨by omega,h2⟩
    rintro ⟨h1,h2⟩
    exact ⟨lt_of_le_of_lt (by exact_mod_cast h1) lo,
      hi.trans (by exact_mod_cast (show k+1 ≤ 2*p by omega))⟩
  unfold G Z primes
  congr 1
  rw [sum_filter,sum_filter]
  apply sum_congr rfl
  intro p _
  by_cases h : active p k
  · have ac : a < 2*p := lt_of_le_of_lt (mem_Ico.mp hk).1 h.2
    simp [eq,h,ac]
  · simp [eq,h]

lemma cell_integrand {a d k : ℕ} (ha : 2 ≤ a) (hk : k ∈ Ico a d) (m : ℕ → ℤ) :
    Set.EqOn (fun u => W u * |G d m u|)
      (fun u => (W u * exp (-u/2)) * |Z (primes a d) m k|)
      (Set.Ioc (log (k:ℝ)) (log ((k+1:ℕ):ℝ))) := by
  intro u hu
  simp only [trace_cell ha hk m hu, abs_mul, abs_of_pos (exp_pos _), mul_assoc]

lemma cell_le {a d k : ℕ} (ha : 2 ≤ a) (hk : k ∈ Ico a d) :
    log (k:ℝ) ≤ log ((k+1:ℕ):ℝ) := by
  have hk0 : 0 < k := by have := (mem_Ico.mp hk).1; omega
  exact (log_lt_log (by positivity) (by exact_mod_cast Nat.lt_succ_self k)).le

-- Kernel computation adapted from orb-turn-free/proofs/VolumeKernel.lean.
def primitiveWeight (x : ℝ) := 2/x - 4/(3*x^2)
lemma primitive (u : ℝ) :
    W u * exp (-u/2) = 2 * Real.exp ((-1)*u) - 8/3 * Real.exp ((-2)*u) := by
  rw [W, sub_mul,mul_assoc,mul_assoc (8/3 : ℝ), ← Real.exp_add, ← Real.exp_add]
  rw [show -u/2 + -u/2 = -1*u by ring, show -3*u/2 + -u/2 = -2*u by ring]

theorem kernel_integral (a b : ℝ) :
    (∫ u in a..b, W u * exp (-u/2)) = primitiveWeight (exp a) - primitiveWeight (exp b) := by
  simp_rw [primitive]
  rw [intervalIntegral.integral_sub
    ((show Continuous (fun u : ℝ => (2:ℝ)*exp (-1*u)) by fun_prop).intervalIntegrable a b)
    ((show Continuous (fun u : ℝ => 8/3*exp (-2*u)) by fun_prop).intervalIntegrable a b),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_comp_mul_left Real.exp (by norm_num : (-1:ℝ) ≠ 0),
    intervalIntegral.integral_comp_mul_left Real.exp (by norm_num : (-2:ℝ) ≠ 0),
    integral_exp, integral_exp, smul_eq_mul, smul_eq_mul]
  have hh (x : ℝ) : exp (-2*x) = ((exp x)^2)⁻¹ := by
    rw [show -2*x = -(x+x) by ring,Real.exp_neg,Real.exp_add,pow_two]
  rw [hh,hh,neg_one_mul,neg_one_mul,Real.exp_neg,Real.exp_neg,primitiveWeight,primitiveWeight]
  field_simp
  ring


theorem integral_cells {a d : ℕ} (ha : 2 ≤ a) (had : a < d) (m : ℕ → ℤ) :
    UW a d m = volume a d m Φ := by
  have hint (k : ℕ) (hk : k ∈ Ico a d) :
      IntervalIntegrable (fun u => W u * |G d m u|) MeasureTheory.volume
        (log (k:ℝ)) (log ((k+1:ℕ):ℝ)) := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (cell_le ha hk),
      integrableOn_congr_fun (cell_integrand ha hk m) measurableSet_Ioc,
      ← intervalIntegrable_iff_integrableOn_Ioc_of_le (cell_le ha hk)]
    apply Continuous.intervalIntegrable
    unfold W
    fun_prop
  unfold UW volume
  rw [← intervalIntegral.sum_integral_adjacent_intervals_Ico (a:=fun i => log (i:ℝ)) had.le (fun k hk => hint k (mem_Ico.mpr hk))]
  apply sum_congr rfl
  intro k hk
  have h0 : 0 < k := by have := (mem_Ico.mp hk).1; omega
  rw [intervalIntegral.integral_congr_Ioo_of_le (cell_le ha hk)
    ((cell_integrand ha hk m).mono Set.Ioo_subset_Ioc_self),
    intervalIntegral.integral_mul_const, kernel_integral, exp_log (by positivity), exp_log (by positivity)]
  unfold primitiveWeight Φ
  push_cast
  ring

theorem weighted_iff {a d : ℕ} (ha : 2 ≤ a) (had : a < d) {m n : ℕ → ℤ}
    (hm : ∀ p ∈ primes a d, mark (m p)) (hn : ∀ p ∈ primes a d, mark (n p)) :
    UW a d m = UW a d n ↔ ∀ p : ℕ, p.Prime → p ≠ 23 → a < 2*p → p < d → m p = n p := by
  rw [integral_cells ha had, integral_cells ha had, identify had hm hn]
  constructor
  · intro h p hp h23 h1 h2
    exact h p (mem_filter.mpr ⟨mem_range.mpr h2,hp,h23,h1⟩)
  intro h p hp
  obtain ⟨h2,hp,h23,h1⟩ := mem_filter.mp hp
  exact h p hp h23 h1 (mem_range.mp h2)

#print axioms integral_cells
#print axioms weighted_iff


def U (a d : ℕ) (m : ℕ → ℤ) := ∫ u in log (a:ℝ)..log (d:ℝ), |G d m u|

lemma cut_trace {a d : ℕ} (ha : 2 ≤ a) {u : ℝ} (hu : log (a:ℝ) < u) (m : ℕ → ℤ) :
    G d m u = exp (-u/2) * ∑ p ∈ primes a d,
      ((if (p:ℝ) < exp u ∧ exp u ≤ 2*p then m p else 0 : ℤ) : ℝ) * log p := by
  have ha0 : 0 < a := by omega
  have lo := (log_lt_iff_lt_exp (show 0 < (a:ℝ) by positivity)).mp hu
  unfold G primes
  congr 1
  rw [sum_filter,sum_filter]
  apply sum_congr rfl
  intro p _
  by_cases h : (p:ℝ) < exp u ∧ exp u ≤ 2*p
  · have ac : a < 2*p := by exact_mod_cast lt_of_lt_of_le lo h.2
    simp [ac]
  · simp [h]

theorem ordinary_of_agree {a d : ℕ} (ha : 2 ≤ a) (had : a < d) {m n : ℕ → ℤ}
    (he : ∀ p ∈ primes a d, m p = n p) : U a d m = U a d n := by
  have ha0 : 0 < a := by omega
  unfold U
  apply intervalIntegral.integral_congr_Ioo_of_le
    (log_lt_log (by positivity) (by exact_mod_cast had)).le
  intro u hu
  simp only [cut_trace ha hu.1]
  congr 2
  apply sum_congr rfl
  intro p hp
  rw [he p hp]

theorem ordinary_plateau {a d : ℕ} (ha : 2 ≤ a) (had : a < d) {m n : ℕ → ℤ}
    (hm : ∀ p ∈ primes a d, mark (m p)) (hn : ∀ p ∈ primes a d, mark (n p))
    (full : ∀ p ∈ primes a d, p ≤ a ∧ d ≤ 2*p) :
    U a d m = U a d n ↔ ∀ p ∈ primes a d, m p = n p := by
  refine ⟨?_,ordinary_of_agree ha had⟩
  intro he
  have ha0 : 0 < a := by omega
  have hd0 : 0 < d := by omega
  have lt : log (a:ℝ) < log (d:ℝ) := log_lt_log (by positivity) (by exact_mod_cast had)
  let C (s : ℕ → ℤ) := |∑ p ∈ primes a d, (s p:ℝ)*log p|
  have g (u : ℝ) (hu : u ∈ Set.Ioo (log (a:ℝ)) (log (d:ℝ))) (s : ℕ → ℤ) :
      |G d s u| = exp (-u/2)*C s := by
    rw [cut_trace ha hu.1, abs_mul, abs_of_pos (exp_pos _)]
    unfold C
    congr 2
    apply sum_congr rfl
    intro p hp
    have lower := (log_lt_iff_lt_exp (show 0 < (a:ℝ) by positivity)).mp hu.1
    have upper := (lt_log_iff_exp_lt (show 0 < (d:ℝ) by positivity)).mp hu.2
    have e : (p:ℝ) < exp u ∧ exp u ≤ 2*p :=
      ⟨lt_of_le_of_lt (by exact_mod_cast (full p hp).1) lower,
        upper.le.trans (by exact_mod_cast (full p hp).2)⟩
    simp [e]
  have uc (s : ℕ → ℤ) :
      U a d s = (∫ u in log (a:ℝ)..log (d:ℝ), exp ((-1/2)*u)) * C s := by
    unfold U
    rw [← intervalIntegral.integral_mul_const]
    apply intervalIntegral.integral_congr_Ioo_of_le lt.le
    intro u hu
    exact (g u hu s).trans (by rw [show -u/2=(-1/2)*u by ring])
  have pos : 0 < ∫ u in log (a:ℝ)..log (d:ℝ), exp ((-1/2)*u) := by
    rw [intervalIntegral.integral_comp_mul_left Real.exp (by norm_num : (-1/2:ℝ) ≠ 0),
      integral_exp,smul_eq_mul]
    exact mul_pos_of_neg_of_neg (by norm_num) (sub_neg.mpr (exp_lt_exp.mpr
      (mul_lt_mul_of_neg_left lt (by norm_num))))
  rw [uc,uc] at he
  have eq := mul_left_cancel₀ pos.ne' he
  apply (identify had hm hn).mp
  rw [← integral_cells ha had, ← integral_cells ha had]
  unfold UW
  apply intervalIntegral.integral_congr_Ioo_of_le lt.le
  intro u hu
  simp only [g u hu, eq]

#print axioms ordinary_of_agree
#print axioms ordinary_plateau
end Orb30.Weighted
end

