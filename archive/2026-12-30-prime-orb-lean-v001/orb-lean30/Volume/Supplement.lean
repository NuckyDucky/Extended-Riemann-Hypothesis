import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Nat.Squarefree
import Mathlib.FieldTheory.Galois.Infinite
import Mathlib.FieldTheory.AlgebraicClosure
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.NumberTheory.Real.Irrational
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

noncomputable section
namespace Orb30.Supplement
open Finset Real
abbrev K := algebraicClosure ℚ ℂ

def root (n : ℕ) : K := ⟨((√(n:ℝ)):ℂ),by
  apply mem_algebraicClosure_iff.mpr
  apply IsAlgebraic.of_pow (n:=2) (by decide)
  rw [← Complex.ofReal_pow, Real.sq_sqrt (by positivity), Complex.ofReal_natCast]
  exact isAlgebraic_natCast n⟩

lemma square (n : ℕ) : (root n)^2 = (n:K) := by
  apply Subtype.ext
  change ((√(n:ℝ):ℝ):ℂ)^2 = _
  rw [← Complex.ofReal_pow, Real.sq_sqrt (by positivity), Complex.ofReal_natCast]
  simp

lemma flips {n : ℕ} (hn : ¬IsSquare n) :
    ∃ f : K ≃ₐ[ℚ] K, f (root n) ≠ root n := by
  by_contra! he
  have h : root n ∈ Set.range (algebraMap ℚ K) :=
    (InfiniteGalois.mem_range_algebraMap_iff_fixed (root n)).mpr he
  obtain ⟨q,hq⟩ := h
  apply irrational_sqrt_natCast_iff.mpr hn
  refine ⟨q,Complex.ofReal_injective ?_⟩
  have hq' := congrArg (fun z : K => (z:ℂ)) hq
  simpa [root] using hq'

/-- Filter a relation by automorphism averaging. Only a single rational
summand needs to be distinguished, without a square-class basis. -/
lemma rational_term (s : Finset ℕ) (n : ℕ → ℕ) (w : ℕ → ℚ) (j : ℕ)
    (hj : j ∈ s) (hj' : ∀ f : K ≃ₐ[ℚ] K, f (root (n j)) = root (n j))
    (ho : ∀ i ∈ s, i ≠ j → ¬ IsSquare (n i))
    (hz : ∑ i ∈ s, (w i:K)*root (n i) = 0) :
    (w j:K)*root (n j) = 0 := by
  classical
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    by_cases h : ∃ i ∈ s, i ≠ j
    · obtain ⟨i,hi,hne⟩ := h
      obtain ⟨f,hf⟩ := flips (ho i hi hne)
      let t := s.filter (fun k => f (root (n k)) = root (n k))
      have ht : t ⊂ s := ⟨filter_subset _ _,fun e => hf (mem_filter.mp (e hi)).2⟩
      refine ih t ht (mem_filter.mpr ⟨hj,hj' f⟩)
        (fun k hk => ho k (ht.1 hk)) ?_
      have eq : 2 * ∑ k ∈ t, (w k:K)*root (n k) =
          (∑ k ∈ s, (w k:K)*root (n k)) + f (∑ k ∈ s, (w k:K)*root (n k)) := by
        unfold t
        rw [sum_filter, mul_sum, map_sum, ← sum_add_distrib]
        apply sum_congr rfl
        intro k _
        have hs : f (root (n k))^2 = root (n k)^2 := by rw [← map_pow, square, map_natCast]
        rw [map_mul,map_ratCast]
        rcases sq_eq_sq_iff_eq_or_eq_neg.mp hs with he|he
        · rw [ite_eq_left he, he]; ring
        by_cases e : f (root (n k)) = root (n k)
        · rw [ite_eq_left e, e]; ring
        rw [ite_eq_right e, he]; ring
      rw [hz,map_zero,add_zero] at eq
      exact (mul_eq_zero.mp eq).resolve_left (by norm_num)
    · have e : s = {j} := by
        ext i
        rw [mem_singleton]
        exact ⟨fun hi => Classical.byContradiction fun ne => h ⟨i,hi,ne⟩, fun he => he.symm ▸ hj⟩
      simpa [e] using hz

#print axioms rational_term
lemma independent (s : Finset ℕ) (w : ℕ → ℚ) (j : ℕ) (hj : j ∈ s) (hp : 0 < j)
    (ho : ∀ i ∈ s, i ≠ j → ¬ IsSquare (j*i))
    (hz : ∑ i ∈ s, (w i:ℝ)*√(i:ℝ) = 0) : w j = 0 := by
  have e : root (j*j) = (j:K) := by
    apply Subtype.ext
    simp [root,Real.sqrt_mul (by positivity : (0:ℝ) ≤ j)]
  have hz' : ∑ i ∈ s, (w i:K)*root (j*i) = 0 := by
    apply Subtype.ext
    have hs : ∑ i ∈ s, (w i:ℝ)*√((j*i:ℕ):ℝ) = 0 := by
      calc
        _ = √(j:ℝ) * ∑ i ∈ s, (w i:ℝ)*√(i:ℝ) := by
          rw [mul_sum]
          apply sum_congr rfl
          intro i _
          rw [Nat.cast_mul,Real.sqrt_mul (by positivity)]
          ring
        _ = 0 := by rw [hz,mul_zero]
    simpa [root] using congrArg Complex.ofReal hs
  have hd := rational_term s (fun i => j*i) w j hj
    (fun f => by rw [e,map_natCast]) ho hz'
  rw [e] at hd
  exact_mod_cast (mul_eq_zero.mp hd).resolve_right (show (j:K) ≠ 0 by exact_mod_cast hp.ne')

#print axioms independent
variable {l r i j : ℕ}
lemma unique (hl : 2 ≤ l) (h1 : l < j) (h2 : j < r) (hr : r ≤ 2*l)
    (h : j.Prime ∨ ∃ q, Nat.Prime q ∧ j = 2*q)
    (hi : i ∈ Ico l (r+1)) (hne : i ≠ j) : ¬ IsSquare (j*i) := by
  obtain ⟨hi1,hi2⟩ := mem_Ico.mp hi
  rintro ⟨k,hk⟩
  have hj : Squarefree j ∨ j = 4 := by
    rcases h with h|⟨q,hq,e⟩
    · exact .inl h.squarefree
    by_cases he : 2 = q
    · right; omega
    left
    rw [e,Nat.squarefree_mul ((Nat.coprime_primes Nat.prime_two hq).mpr he)]
    exact ⟨Nat.prime_two.squarefree,hq.squarefree⟩
  rcases hj with hsf | h4
  · have hd : j ∣ k := (hsf.dvd_pow_iff_dvd (by decide : 2 ≠ 0)).mp
      (by rw [pow_two,← hk]; exact dvd_mul_right _ _)
    obtain ⟨t,ht⟩ := hd
    rw [ht] at hk
    have e : i = j*(t*t) := by
      apply Nat.eq_of_mul_eq_mul_left (by omega : 0 < j)
      rw [hk]; ring
    by_cases ht2 : 2 ≤ t
    · have hb : 4 ≤ t*t := by nlinarith
      have := Nat.mul_le_mul_left j hb
      omega
    have : t = 0 ∨ t = 1 := by omega
    rcases this with rfl|rfl <;> simp at e <;> omega
  · rw [h4] at hk
    have hk' : k = 4 := by
      by_cases h5 : 5 ≤ k
      · nlinarith
      by_cases h3 : k ≤ 3
      · nlinarith
      omega
    rw [hk'] at hk
    omega

#print axioms unique
/-- Endpoint-extended finite difference. -/
def δ (h : ℕ → ℤ) (l r j : ℕ) := (if j = r then 0 else h j) - (if j = l then 0 else h (j-1))

lemma parts (h : ℕ → ℤ) (f : ℕ → ℝ) (hlr : l < r) :
    ∑ k ∈ Ico l r, (h k:ℝ)*(f k-f (k+1)) =
      ∑ k ∈ Ico l (r+1), (δ h l r k : ℝ) * f k := by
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


def Ψ (n : ℕ) : ℝ := 2 / √(n:ℝ)

lemma as_root (i : ℕ) (z : ℤ) (hi : 0 < i) :
    (z:ℝ)*Ψ i = ((2*z/i:ℚ):ℝ) * √(i:ℝ) := by
  unfold Ψ
  push_cast
  have h : 0 < (i:ℝ) := by exact_mod_cast hi
  field_simp
  rw [Real.sq_sqrt h.le]

theorem ordinary_jump (hl : 2 ≤ l) (hlr : l < r) (hr : r ≤ 2*l) (h : ℕ → ℤ)
    (hne : h l ≠ 0)
    (hc : ∀ j : ℕ, l < j → j < r → h j ≠ h (j-1) → Nat.Prime j ∨ ∃ q, Nat.Prime q ∧ j = 2*q) :
    ∑ k ∈ Ico l r, (h k:ℝ)*(Ψ k-Ψ (k+1)) ≠ 0 := by
  intro hz
  have hsum := hz
  rw [parts h Ψ hlr] at hz
  have hs (j : ℕ) (hj : l < j) (hj' : j < r) : h j = h (j-1) := by
    by_contra hd
    have hen := hc j hj hj' hd
    let w (i : ℕ) : ℚ := 2 * δ h l r i / i
    have eq : ∑ k ∈ Ico l (r+1), (w k:ℝ)*√(k:ℝ) = 0 := by
      rw [← hz]
      apply sum_congr rfl
      intro i hi
      exact (as_root i _ (by have := (mem_Ico.mp hi).1; omega)).symm
    have he := independent _ w j (mem_Ico.mpr (by omega : l ≤ j ∧ j < r+1))
      (by omega) (fun _ hi e => unique hl hj hj' hr hen hi e) eq
    have hj0 : (j:ℚ) ≠ 0 := by exact_mod_cast (show j ≠ 0 by omega)
    have hneq : (δ h l r j:ℚ) ≠ 0 := by
      exact_mod_cast (show δ h l r j ≠ 0 by simp [δ,hj.ne',hj'.ne,sub_eq_zero,hd])
    exact div_ne_zero (mul_ne_zero (by norm_num) hneq) hj0 he
  have eq (k : ℕ) (hk : l ≤ k) (hk' : k < r) : h k = h l := by
    induction k, hk using Nat.le_induction with
    | base => rfl
    | succ k hk ih => rw [hs _ (by omega) hk', Nat.add_sub_cancel, ih (by omega)]
  have e : -(h l:ℝ)*(Ψ r - Ψ l) = 0 := by
    rw [← sum_Ico_sub Ψ hlr.le, mul_sum, ← hsum]
    apply sum_congr rfl
    intro k hk
    rw [eq k (mem_Ico.mp hk).1 (mem_Ico.mp hk).2]
    ring
  have h1 : 0 < (l:ℝ) := by exact_mod_cast (show 0 < l by omega)
  have h2 : (l:ℝ) < r := by exact_mod_cast hlr
  have lt : Ψ r < Ψ l := div_lt_div_of_pos_left (by norm_num)
    (Real.sqrt_pos.mpr h1) (Real.sqrt_lt_sqrt h1.le h2)
  exact mul_ne_zero (neg_ne_zero.mpr (by exact_mod_cast hne : (h l:ℝ) ≠ 0))
    (sub_ne_zero.mpr lt.ne) e


-- The following support and trace lemmas are shared in source with Weighted.lean.
-- Re-elaborated here to avoid external project imports.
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

def mark (t : ℤ) := t = 0 ∨ t = 1 ∨ t = -2

lemma distinct {m n s t : ℤ} (hm : mark m) (hn : mark n) (hne : m ≠ n)
    (hs : m = 0 ∨ s = 1 ∨ s = -1) (ht : n = 0 ∨ t = 1 ∨ t = -1) :
    |m*s-n*t| ≤ 3 ∧ m*s-n*t ≠ 0 := by
  rw [abs_le]
  rcases hm with rfl|rfl|rfl <;> rcases hn with rfl|rfl|rfl <;>
    norm_num at * <;> omega

def restricted (l r : ℕ) (h : ℕ → ℤ) :=
  ∀ j, l < j → j < r → h j ≠ h (j-1) → Nat.Prime j ∨ ∃ q, Nat.Prime q ∧ j = 2*q

def G (d : ℕ) (m : ℕ → ℤ) (u : ℝ) :=
  exp (-u/2) * ∑ p ∈ (range d).filter (fun q => Nat.Prime q ∧ q ≠ 23),
    ((if (p:ℝ) < exp u ∧ exp u ≤ 2*p then m p else 0 : ℤ) : ℝ) * log p

def U (a d : ℕ) (m : ℕ → ℤ) := ∫ u in log (a:ℝ)..log (d:ℝ), |G d m u|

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

lemma cell_le {a d k : ℕ} (ha : 2 ≤ a) (hk : k ∈ Ico a d) :
    log (k:ℝ) ≤ log ((k+1:ℕ):ℝ) := by
  have hk0 : 0 < k := by have := (mem_Ico.mp hk).1; omega
  exact (log_lt_log (by positivity) (by exact_mod_cast Nat.lt_succ_self k)).le


def cells (a d : ℕ) (m : ℕ → ℤ) (f : ℕ → ℝ) :=
  ∑ k ∈ Ico a d, (f k - f (k+1)) * |Z (primes a d) m k|

def coefficient (a d : ℕ) (m : ℕ → ℤ) (f : ℕ → ℝ) (p : ℕ) : ℝ :=
  ∑ k ∈ Ico (max a p) (min d (2*p)),
    ((m p * σ (primes a d) m k : ℤ) : ℝ) * (f k - f (k+1))

theorem expansion (a d : ℕ) (m : ℕ → ℤ) (f : ℕ → ℝ) :
    cells a d m f = ∑ p ∈ primes a d, (coefficient a d m f p : ℝ) * log p := by
  let S := primes a d
  have he (k : ℕ) : |Z S m k| = (σ S m k : ℝ) * Z S m k := by
    unfold σ
    split
    · rename_i e; rw [e]; simp
    split
    · rename_i hz; simp [abs_of_pos hz]
    · rename_i hz; simp [abs_of_nonpos (le_of_not_gt hz)]
  unfold cells
  change (∑ k ∈ Ico a d, _ * |Z S m k|) = _
  simp_rw [he, Z, mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro q _
  have hfilter : (Ico a d).filter (active q) = Ico (max a q) (min d (2*q)) := by
    ext k
    simp only [mem_filter, mem_Ico, active]; omega
  rw [coefficient, ← hfilter, sum_mul, sum_filter]
  apply sum_congr rfl
  intro k _
  by_cases e : active q k
  · simp only [ite_eq_left e, Int.cast_mul]
    unfold S
    ring
  · simp [e]


lemma exp_factor {k : ℕ} (hk : 0 < k) : exp ((-1/2)*log (k:ℝ)) = 1/√(k:ℝ) := by
  have h : exp ((1/2)*log (k:ℝ)) = √(k:ℝ) := by
    symm
    apply (Real.sqrt_eq_iff_eq_sq (by positivity) (exp_pos _).le).mpr
    rw [sq, ← exp_add, show (1/2)*log (k:ℝ)+(1/2)*log (k:ℝ) = log (k:ℝ) by ring,exp_log (by positivity)]
  rw [neg_div,neg_mul,exp_neg,h,one_div]

lemma partition {a d : ℕ} (ha : 2 ≤ a) (had : a < d) (m : ℕ → ℤ) :
    U a d m = cells a d m Ψ := by
  have e (k : ℕ) (hk : k ∈ Ico a d) : Set.EqOn (fun u => |G d m u|)
      (fun u => exp ((-1/2)*u) * |Z (primes a d) m k|) (Set.Ioc (log (k:ℝ)) (log ((k+1:ℕ):ℝ))) := by
    intro u hu
    simp only [trace_cell ha hk m hu, abs_mul, abs_of_pos (exp_pos _),
      show -u/2=(-1/2)*u by ring]
  have hint (k : ℕ) (hk : k ∈ Ico a d) :
      IntervalIntegrable (fun u => |G d m u|) MeasureTheory.volume
        (log (k:ℝ)) (log ((k+1:ℕ):ℝ)) := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (cell_le ha hk),
      MeasureTheory.integrableOn_congr_fun (e k hk) measurableSet_Ioc,
      ← intervalIntegrable_iff_integrableOn_Ioc_of_le (cell_le ha hk)]
    apply Continuous.intervalIntegrable
    fun_prop
  unfold U cells
  rw [← intervalIntegral.sum_integral_adjacent_intervals_Ico (a:=fun i => log (i:ℝ))
    had.le (fun k hk => hint k (mem_Ico.mpr hk))]
  apply sum_congr rfl
  intro k hk
  have h0 : 0 < k := by have := (mem_Ico.mp hk).1; omega
  rw [intervalIntegral.integral_congr_Ioo_of_le (cell_le ha hk) ((e k hk).mono Set.Ioo_subset_Ioc_self),
    intervalIntegral.integral_mul_const,
    intervalIntegral.integral_comp_mul_left Real.exp (by norm_num : (-1/2:ℝ) ≠ 0),
    integral_exp, smul_eq_mul, exp_factor h0, exp_factor (by omega : 0 < k+1)]
  unfold Ψ
  ring

lemma alg (a d p : ℕ) (m : ℕ → ℤ) : IsAlgebraic ℚ (coefficient a d m Ψ p) := by
  apply mem_algebraicClosure_iff.mp
  unfold coefficient
  apply sum_mem
  intro k _
  apply mul_mem
  · exact mem_algebraicClosure_iff.mpr (isAlgebraic_intCast _)
  have hψ (i : ℕ) : Ψ i ∈ algebraicClosure ℚ ℝ := by
    unfold Ψ
    apply div_mem
    · exact mem_algebraicClosure_iff.mpr (by simpa using (isAlgebraic_natCast (R:=ℚ) (A:=ℝ) 2))
    apply mem_algebraicClosure_iff.mpr
    apply IsAlgebraic.of_pow (n:=2) (by decide)
    rw [Real.sq_sqrt (by positivity)]
    exact isAlgebraic_natCast _
  exact sub_mem (hψ k) (hψ _)

/-- A collision with any differing mark supplies a nontrivial algebraic
linear relation among the logs of the primes in the interval. -/
theorem collision {a d : ℕ} (ha2 : 2 ≤ a) (had : a < d) {m n : ℕ → ℤ}
    (hm : ∀ p ∈ primes a d, mark (m p)) (hn : ∀ p ∈ primes a d, mark (n p))
    (heq : U a d m = U a d n) (hp : p ∈ primes a d) (hne : m p ≠ n p) :
    ∃ c : ℕ → ℝ, (∀ q, IsAlgebraic ℚ (c q)) ∧ c p ≠ 0 ∧
      ∑ q ∈ primes a d, c q * log q = 0 := by
  refine ⟨fun q => coefficient a d m Ψ q - coefficient a d n Ψ q,
    fun q => mem_algebraicClosure_iff.mp (sub_mem
      (mem_algebraicClosure_iff.mpr (alg a d q m)) (mem_algebraicClosure_iff.mpr (alg a d q n))), ?_, ?_⟩
  · intro he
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
    apply ordinary_jump hl hlr hr h (ctrl l (mem_Ico.mpr ⟨le_rfl,hlr⟩)).2 hc
    simp only [h, Int.cast_sub, sub_mul, sum_sub_distrib]
    exact he

  · rw [partition ha2 had,partition ha2 had,expansion,expansion] at heq
    simp_rw [sub_mul,sum_sub_distrib]
    exact sub_eq_zero.mpr heq

#print axioms partition
#print axioms collision


/-- Turn.tex 182. A candidate other than the true mark is strictly farther
from the measured difference than the true mark. -/
theorem noise {P N P' N' Q R Q' R' D E ε η L : ℝ}
    (hD : 0 < D) (hE : 0 < E) (hL : 0 < L)
    (he : |P'-P| + |N'-N| ≤ ε) (hf : |Q'-Q| + |R'-R| ≤ η)
    (ht : ε/D + η/E < L/2)
    {m n : ℤ} (hne : m ≠ n)
    (htrue : (P-N)/D - (Q-R)/E = m*L) :
    let measured := (P'-N')/D - (Q'-R')/E
    |measured - m*L| < |measured - n*L| := by
  let measured := (P'-N')/D - (Q'-R')/E
  have hb : |measured - m*L| < L/2 := by
    rw [← htrue, show measured - ((P-N)/D - (Q-R)/E) =
        ((P'-P)-(N'-N))/D - ((Q'-Q)-(R'-R))/E by unfold measured; ring]
    apply lt_of_le_of_lt (abs_sub _ _)
    rw [abs_div, abs_div, abs_of_pos hD, abs_of_pos hE]
    exact lt_of_le_of_lt (add_le_add (div_le_div_of_nonneg_right ((abs_sub _ _).trans he) hD.le)
      (div_le_div_of_nonneg_right ((abs_sub _ _).trans hf) hE.le)) ht
  have sep : L ≤ |(m:ℝ)*L - n*L| := by
    rw [← sub_mul, abs_mul,abs_of_pos hL]
    have h : 1 ≤ |(m:ℝ) - n| := by
      exact_mod_cast (show (1:ℤ) ≤ |m-n| by
        have hpos : 0 < |m - n| := abs_pos.mpr (sub_ne_zero.mpr hne)
        omega)
    exact le_mul_of_one_le_left hL.le h
  have htri := abs_sub (measured - (n:ℝ)*L) (measured - (m:ℝ)*L)
  rw [show measured - (n:ℝ)*L - (measured - (m:ℝ)*L) = m*L - n*L by ring] at htri
  change |measured - m*L| < |measured - n*L|
  linarith
#print axioms noise

/-- The finite mass identities in Volumes.tex 280, after integrating the
individual pulses. The full support S is arbitrary, as are the observed
and full weights ω and λ. -/
def turnSum (S : Finset ℕ) (m : ℕ → ℤ) (w : ℕ → ℝ) :=
  3 * ∑ p ∈ S, if m p = 1 then w p else 0

def evenSum (S : Finset ℕ) (m : ℕ → ℤ) (w : ℕ → ℝ) :=
  ∑ p ∈ S, if m p ≠ 0 then w p else 0

def net (S : Finset ℕ) (m : ℕ → ℤ) (w : ℕ → ℝ) := ∑ p ∈ S, (m p:ℝ)*w p

theorem mass {m : ℕ → ℤ} (hm : ∀ p ∈ S, mark (m p)) (w : ℕ → ℝ) :
    turnSum S m w = 2*evenSum S m w + net S m w := by
  unfold turnSum evenSum net
  rw [mul_sum,mul_sum,← sum_add_distrib]
  apply sum_congr rfl
  intro p hp
  rcases hm p hp with h|h|h <;> norm_num [h]; ring

theorem mass_bounds {m : ℕ → ℤ} (hm : ∀ p ∈ S, mark (m p)) (w v : ℕ → ℝ)
    (hw : ∀ p ∈ S, 0 ≤ w p) (hv : ∀ p ∈ S, w p ≤ v p) :
    2*evenSum S m w + net S m w ≤ turnSum S m v ∧
    turnSum S m v ≤ 2*evenSum S m w + net S m w + 3*(evenSum S m v-evenSum S m w) ∧
    turnSum S m v ≤ 3*(∑ p ∈ S, v p) - (∑ p ∈ S, w p) + net S m w := by
  simp only [← mass hm]
  unfold turnSum evenSum net
  simp only [mul_sum,← sum_sub_distrib,← sum_add_distrib]
  refine ⟨sum_le_sum ?_,sum_le_sum ?_,sum_le_sum ?_⟩
  all_goals
    intro p hp
    have h0 := hw p hp
    have h1 := hv p hp
    rcases hm p hp with h|h|h <;> norm_num [h] <;> linarith

#print axioms mass
#print axioms mass_bounds

/-- The fixed-parity stability estimate of 19.1 after complete pulse
integration. P is the integrated positive part and N the negative one. -/
theorem limitation {m n : ℕ → ℤ} (hm : ∀ p ∈ S, mark (m p)) (hn : ∀ p ∈ S, mark (n p))
    (parity : ∀ p ∈ S, m p ≠ 0 ↔ n p ≠ 0)
    (w : ℕ → ℝ) {P N P' N' : ℝ}
    (he : net S m w = P-N) (he' : net S n w = P'-N')
    (hP : 0 ≤ P) (hP' : 0 ≤ P') (hu : P ≤ evenSum S m w) (hu' : P' ≤ evenSum S n w) :
    |turnSum S m w - turnSum S n w| ≤ 2*evenSum S m w + |(P+N)-(P'+N')| := by
  have h : evenSum S n w = evenSum S m w := by
    apply sum_congr rfl
    intro p hp
    simp only [parity p hp]
  rw [mass hm,mass hn,he,he',h]
  rw [h] at hu'
  have t := le_abs_self ((P+N)-(P'+N'))
  have t' := neg_le_abs ((P+N)-(P'+N'))
  rw [abs_le]
  constructor <;> linarith
#print axioms limitation


open MeasureTheory
/-- Integrate an arbitrary finite family of nonnegative observed pulses on
the observed measure. An arbitrary subset of heights is allowed by using
the restricted measure. -/
theorem pulse_integral (μ : Measure ℝ) {m : ℕ → ℤ} (hm : ∀ p ∈ S, mark (m p))
    (x : ℕ → ℝ → ℝ) (hi : ∀ p ∈ S, Integrable (x p) μ)
    (hx : ∀ p ∈ S, ∀ u, 0 ≤ x p u) :
    let w (p : ℕ) := ∫ u, x p u ∂μ
    let g (u : ℝ) := ∑ p ∈ S, (m p:ℝ)*x p u
    let P := ∫ u, max (g u) 0 ∂μ
    let N := ∫ u, max (-g u) 0 ∂μ
    net S m w = P-N ∧ 3*P ≤ turnSum S m w := by
  intro w g P N
  have hi' : ∀ p ∈ S, Integrable (fun u => (m p:ℝ)*x p u) μ :=
    fun p hp => (hi p hp).const_mul _
  have hg : Integrable g μ := integrable_finsetSum S hi'
  constructor
  · have eq : P-N = ∫ u, g u ∂μ := by
      unfold P N
      rw [← integral_sub hg.pos_part hg.neg_part]
      apply integral_congr_ae
      filter_upwards with u
      rcases le_total (g u) 0 with hu|hu
      · rw [max_eq_right hu,max_eq_left (neg_nonneg.mpr hu)]; ring
      · rw [max_eq_left hu,max_eq_right (neg_nonpos.mpr hu)]; ring
    rw [eq]
    unfold g
    rw [integral_finsetSum S hi']
    unfold net w
    simp only [integral_const_mul]
  let y (p : ℕ) (u : ℝ) := if m p = 1 then x p u else 0
  have hy (p : ℕ) (hp : p ∈ S) : Integrable (y p) μ := by
    by_cases e : m p = 1
    · simpa [y,e] using hi p hp
    · simp [y,e]
  have hle : P ≤ ∫ u, ∑ p ∈ S, y p u ∂μ := by
    apply integral_mono hg.pos_part (integrable_finsetSum S hy)
    intro u
    apply max_le
    · apply sum_le_sum
      intro p hp
      have h0 := hx p hp u
      rcases hm p hp with h|h|h <;> norm_num [y,h]; linarith
    · apply sum_nonneg
      intro p hp
      unfold y
      split
      · exact hx p hp u
      · exact le_rfl
  rw [integral_finsetSum S hy] at hle
  have eq : ∑ p ∈ S, ∫ u, y p u ∂μ = ∑ p ∈ S, if m p = 1 then w p else 0 := by
    apply sum_congr rfl
    intro p _
    by_cases e : m p = 1 <;> simp [w,y,e]
  rw [eq] at hle
  exact mul_le_mul_of_nonneg_left hle (by norm_num)
#print axioms pulse_integral

end Orb30.Supplement
end

