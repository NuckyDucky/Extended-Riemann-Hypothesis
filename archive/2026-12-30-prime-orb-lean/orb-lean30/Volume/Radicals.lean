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
namespace Orb30.Radicals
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

#print axioms ordinary_jump
end Orb30.Radicals
end

