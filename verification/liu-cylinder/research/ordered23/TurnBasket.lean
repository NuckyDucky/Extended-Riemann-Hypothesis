import TurnAvoid
/-! Exact residual powers after simultaneous rational cancellation.
The product construction follows Pair23.many with new quadratic rows.
All indices refer to the cubic X³-X-1. -/
namespace Plane23.Patch23
open Finset

def left (p : ℕ) := X p / (p:ℤ)
def right (p : ℕ) := (PF.per p : ℤ) / (p:ℤ)
def raw (p : ℕ) := D (X p) (PF.per p)
def nextRow (p i : ℕ) := D (X p - p*(i+1:ℤ)) (PF.per p)
def residual (p : ℕ) := D (left p) (right p)
def ratio (S : Finset ℕ) (k : ℕ → ℕ) :=
  ∏ p ∈ S, ((raw p:ℚ) / nextRow p (k p))

theorem normalize {p : ℕ} (hp : Nat.Prime p) (hn : p ≠ 23) (sel : Missing p) (i : ℕ) :
    raw p = (p:ℤ)^2 * residual p ∧
    nextRow p i = (p:ℤ)^2 * shifted (left p) (right p) i := by
  have a : (p:ℤ)*left p = X p := Int.mul_ediv_cancel' ((detect hp hn).mpr sel)
  have b : (p:ℤ)*right p = PF.per p := Int.mul_ediv_cancel' (per_zero hp hn)
  unfold raw residual nextRow shifted
  rw [← a,← b]
  simp only [form]
  constructor <;> ring

theorem increasing (p i : ℕ) (hp : 0 < p) : 0 < raw p ∧ raw p < nextRow p i := by
  have x : X p < 0 := by unfold X; nlinarith [sq_nonneg (coeff p:ℤ)]
  have y : 0 ≤ (PF.per p:ℤ) := by positivity
  have t : 0 < (p:ℤ)*(i+1:ℤ) := by positivity
  simp only [raw,nextRow,form]
  constructor
  · nlinarith [mul_nonpos_of_nonpos_of_nonneg x.le y]
  · nlinarith [mul_neg_of_neg_of_pos x t,mul_nonneg t.le y]

theorem protect_all (S : Finset ℕ)
    (hs : ∀ p ∈ S, Nat.Prime p ∧ p ≠ 23 ∧ Missing p ∧ 2*S.card < p) :
    ∃ k : ℕ → ℕ, (∀ p ∈ S, k p < 2*S.card+1) ∧
      (∀ p ∈ S, 0 < raw p ∧ raw p < nextRow p (k p)) ∧
      ∀ l ∈ S, ¬ (l:ℤ) ∣ ((ratio S k).den:ℤ) ∧
        ∀ e : ℕ, (l:ℤ)^e ∣ (ratio S k).num ↔ (l:ℤ)^e ∣ ∏ p ∈ S, residual p := by
  choose k small good using fun p => avoid (left p) (right p) S
    (fun l hl => ⟨(hs l hl).1,(hs l hl).2.2.2⟩)
  refine ⟨k,fun p _ => small p,fun p h => increasing p _ (hs p h).1.pos,?_⟩
  let b := fun p => shifted (left p) (right p) (k p)
  have eq : ratio S k = ((∏ p ∈ S, residual p : ℤ):ℚ) / ((∏ p ∈ S, b p : ℤ):ℚ) := by
    rw [Int.cast_prod,Int.cast_prod,← prod_div_distrib]
    apply prod_congr rfl
    intro p h
    obtain ⟨hp,hn,sel,_⟩ := hs p h
    obtain ⟨a,c⟩ := normalize hp hn sel (k p)
    rw [a,c,Int.cast_mul,Int.cast_mul]
    exact mul_div_mul_left _ _ (by exact_mod_cast pow_ne_zero 2 (by exact_mod_cast hp.ne_zero : (p:ℤ) ≠ 0) : (((p:ℤ)^2:ℤ):ℚ) ≠ 0)
  intro l hl
  apply reduced (hs l hl).1 _ eq
  rw [(Nat.prime_iff_prime_int.mp (hs l hl).1).dvd_finsetProd_iff]
  exact fun ⟨p,_,h⟩ => good p l hl h

/-- The second positive shift at 29 cancels the residual 13 from the
first row. Using the first shift at 29 preserves it. -/
theorem collision :
    let a := (raw 13:ℚ) / nextRow 13 0
    let b := (raw 29:ℚ) / nextRow 29 0
    let c := (raw 29:ℚ) / nextRow 29 1
    (13:ℤ) ∣ (a*b).num ∧ ¬ (13:ℤ)^2 ∣ (a*b).num ∧ ¬ (13:ℤ) ∣ (a*c).num := by
  simp only [raw,nextRow,form]
  decide +kernel

#print axioms collision
#print axioms normalize
#print axioms increasing
#print axioms protect_all
end Plane23.Patch23
