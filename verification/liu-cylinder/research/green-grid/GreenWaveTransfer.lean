import GreenMovingCylinder
import GreenPrimeGram

/-! Successive dyadic windows. The earlier entering primes can be
re-used as a decreasing tail. The fresh prefix is the exact signed residual.
All endpoint conventions match the clipped cell definition. -/
noncomputable section
namespace GreenWaveTransfer
open Finset FieldTarget DyadicPrimeWindow SuperZetaResearch.LiuComparison
open GreenMovingCylinder GreenPrimeGram
open GreenWaveCell (X s h)

def strip (l r : ℝ) :=
  ∑ p ∈ Finset.Ico ⌈l⌉₊ ⌈r⌉₊, discriminant23PrimeLogWeight p

theorem split {l m r : ℝ} (h₁ : l ≤ m) (h₂ : m ≤ r) :
    strip l r = strip l m + strip m r :=
  (sum_Ico_consecutive _ (Nat.ceil_mono h₁) (Nat.ceil_mono h₂)).symm

theorem raw {x : ℝ} (hx : 0 ≤ x) :
    window discriminant23PrimeLogWeight x = strip (x/2) x := by
  rw [window_eq_sum _ hx, strip]
  congr 1
  ext n
  simp only [mem_filter, mem_range, mem_Ico, Nat.ceil_le, Nat.lt_ceil]
  exact ⟨fun h => h.2,fun h => ⟨Nat.lt_succ_of_le (Nat.le_floor h.2.le),h⟩⟩

def carry (a x : ℝ) := strip (a/2) a - strip (a/2) (x/2)
def fresh (a x : ℝ) := strip a x

theorem incoming {a x : ℝ} (ha : 0 ≤ a) (hl : a ≤ x) (hr : x ≤ 2*a) :
    window discriminant23PrimeLogWeight x = carry a x + fresh a x := by
  have hv : x/2 ≤ a := by linarith
  rw [raw (ha.trans hl),split hv hl,carry,fresh,split (by linarith : a/2 ≤ x/2) hv]
  ring

def old (a : ℕ) (i : ℕ) := carry a ((i:ℝ)+1)
def newPart (a : ℕ) (i : ℕ) := fresh a ((i:ℝ)+1)

theorem cell {a i : ℕ} (hi : i ∈ Finset.Ico a (2*a)) :
    X i = old a i + newPart a i := by
  obtain ⟨hl,hr⟩ := mem_Ico.mp hi
  have he := window_eq_cellSum discriminant23PrimeLogWeight (m := i)
    (show (i:ℝ) < i+1 by linarith) (by push_cast; rfl)
  rw [X,← he,old,newPart]
  exact incoming (Nat.cast_nonneg a) (by exact_mod_cast hl.trans (Nat.le_succ i))
    (by exact_mod_cast Nat.succ_le_of_lt hr)

theorem full_range {a : ℕ} (ha : 0 < a) :
    s (Real.log a) (Real.log (2*(a:ℝ))) = Finset.Ico a (2*a) := by
  unfold s
  rw [Real.exp_log (by positivity),Real.exp_log (by positivity), Nat.floor_natCast,
      show 2*(a:ℝ) = ((2*a:ℕ):ℝ) by push_cast; rfl,Nat.ceil_natCast]

theorem marked {a : ℕ} (ha : 0 < a) {i : ℕ} (hi : i ∈ s (Real.log a) (Real.log (2*(a:ℝ)))) :
    err (Real.log a) (Real.log (2*(a:ℝ))) (old a) i =
      h (Real.log a) (Real.log (2*(a:ℝ))) i * newPart a i := by
  rw [full_range ha] at hi
  rw [err,mass,mass,weight,cell hi]
  ring

/-- Any prescribed complex weights on the cells work, including integrated
Fourier kernels. Geometry belongs in the weights. -/
def read (t : Finset ℕ) (k : ℕ → ℂ) (f : ℕ → ℝ) := ∑ i ∈ t, k i * (f i : ℂ)

theorem transfer (a : ℕ) (k : ℕ → ℂ) :
    let t := Finset.Ico a (2*a)
    read t k X = read t k (old a) + read t k (newPart a) := by
  dsimp only [read]
  rw [← sum_add_distrib]
  apply sum_congr rfl
  intro i hi
  rw [cell hi,Complex.ofReal_add,mul_add]

theorem by_prime (t : Finset ℕ) (k : ℕ → ℂ) :
    read t k X = ∑ p ∈ indices t, ∑ i ∈ t, k i * (F i p : ℂ) := by
  rw [sum_comm]
  refine sum_congr rfl fun i hi => ?_
  rw [← sum_F t hi,Complex.ofReal_sum,mul_sum]

#print axioms split
#print axioms raw
#print axioms incoming
#print axioms cell
#print axioms full_range
#print axioms marked
#print axioms transfer
#print axioms by_prime
end GreenWaveTransfer
