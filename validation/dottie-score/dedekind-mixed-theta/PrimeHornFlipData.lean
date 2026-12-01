import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Tactic

/-! Integer certificates for the two trace-shell products on raw cutoffs 821 through 853. -/
namespace PrimeHorn.Flip829
open Finset

def hit (p k : ℕ) : Prop := k^3 % p = (3*k^2+23) % p ∧ k ≠ 2 % p
instance (p k : ℕ) : Decidable (hit p k) := inferInstanceAs (Decidable (_ ∧ _))

def codeHits (p : ℕ) : Finset ℕ :=
  (range p).filter (hit p)

def hitsTo (p : ℕ) : ℕ → ℕ
  | 0 => 0
  | k+1 => if hit p k then hitsTo p k + 1 else hitsTo p k

theorem fast_eq (p n : ℕ) :
    hitsTo p n = ((range n).filter (hit p)).card := by
  induction n with
  | zero => simp [hitsTo]
  | succ k ih =>
    rw [hitsTo, range_add_one, filter_insert]
    by_cases h : hit p k <;> simp [h, ih]

def turns : Finset ℕ :=
  {439,443,461,487,491,499,509,541,547,577,587,601,647,653,673,683,739,761,811,823}
def fixedRoots : Finset ℕ := {449,463,593,599,607,691,719,809,821,829,853}

private abbrev Batch (b : ℕ) := ∀ j : Fin 16, let p := 411+16*b+j.val
  p ≤ 853 → p.Prime → (hitsTo p p = 0 ↔ p ∈ turns) ∧ (hitsTo p p = 3 ↔ p ∈ fixedRoots)

set_option maxRecDepth 12000
set_option maxHeartbeats 6000000

theorem counts (b : Fin 28) : Batch b.val := by
  fin_cases b <;> unfold Batch <;> decide +kernel

def productAt (s : Finset ℕ) (m : ℕ) : ℕ :=
  ∏ p ∈ s.filter (fun p => p ≤ m ∧ m < 2*p), p

set_option maxRecDepth 8192 in
theorem product_comparisons : ∀ j : Fin 32, let m := 821+j.val
    0 < productAt fixedRoots m ∧ 0 < productAt turns m ∧
    (if m < 829 then (productAt fixedRoots m)^2 < productAt turns m
     else productAt turns m < (productAt fixedRoots m)^2) := by
  decide +kernel

def checkedPrimes (k : ℕ) : Finset ℕ :=
  (Finset.Icc 411 853).filter fun p => p.Prime ∧ (codeHits p).card = k

theorem classified : checkedPrimes 0 = turns ∧ checkedPrimes 3 = fixedRoots := by
  have hc {p : ℕ} (ha : 411 ≤ p) (hb : p ≤ 853) (hp : p.Prime) :
      ((codeHits p).card = 0 ↔ p ∈ turns) ∧ ((codeHits p).card = 3 ↔ p ∈ fixedRoots) := by
    have h := counts ⟨(p-411)/16, by omega⟩ ⟨(p-411)%16, by omega⟩
    change _ ≤ 853 → Nat.Prime _ → _ at h
    rw [show 411 + 16 * ((p-411)/16) + (p-411)%16 = p by omega] at h
    simpa only [codeHits, fast_eq] using h hb hp
  have hT : ∀ p ∈ turns, (411 ≤ p ∧ p ≤ 853) ∧ p.Prime := by decide +kernel
  have hF : ∀ p ∈ fixedRoots, (411 ≤ p ∧ p ≤ 853) ∧ p.Prime := by decide +kernel
  constructor
  · ext p
    simp only [checkedPrimes, mem_filter, Finset.mem_Icc]
    exact ⟨fun ⟨⟨a,b⟩,hp,e⟩ => (hc a b hp).1.mp e, fun h =>
      ⟨(hT p h).1, (hT p h).2, (hc (hT p h).1.1 (hT p h).1.2 (hT p h).2).1.mpr h⟩⟩
  · ext p
    simp only [checkedPrimes, mem_filter, Finset.mem_Icc]
    exact ⟨fun ⟨⟨a,b⟩,hp,e⟩ => (hc a b hp).2.mp e, fun h =>
      ⟨(hF p h).1, (hF p h).2, (hc (hF p h).1.1 (hF p h).1.2 (hF p h).2).2.mpr h⟩⟩

theorem last_fixed : fixedRoots.filter (fun p => 821 ≤ p) = {821,829,853} := by decide +kernel

end PrimeHorn.Flip829
#print axioms PrimeHorn.Flip829.counts
#print axioms PrimeHorn.Flip829.product_comparisons
