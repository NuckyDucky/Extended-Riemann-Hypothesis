import OddIntegralTrace
/-!
# Computing the moments with integers

After each step I keep the scaled moments in reverse order. The
latest one is at the head and the first one at the end. The proof
below verifies each entry, including the factorial normalization.
-/
namespace SuperZeta.Moments
open Finset

def multiplier (n i : ℕ) : ℕ :=
  Nat.factorial (2*(n+1)) / (Nat.factorial (2*(i+1)) * Nat.factorial (2*(n-i)))

def interior (n : ℕ) (vals : List ℤ) : ℕ → ℤ
  | 0 => 0
  | i+1 => interior n vals i + (multiplier n i:ℤ) * coefficient i * vals[i]?.getD 0

def table : ℕ → List ℤ
  | 0 => []
  | n+1 =>
    let vals := table n
    (-((n:ℤ)+1) * coefficient n - interior n vals n) :: vals

def entry (m : ℕ) : ℤ := (table m).headD 0

theorem multiplier_eq {n i : ℕ} (hi : i < n) : multiplier n i = mult n i := by
  rw [mult, Nat.choose_eq_factorial_div_factorial (by omega),
    show 2*(n+1)-2*(i+1)=2*(n-i) by omega]
  rfl

theorem interior_eq (n : ℕ) (vals : List ℤ) (k : ℕ) :
    interior n vals k = ∑ i ∈ range k,
      (multiplier n i:ℤ) * coefficient i * vals[i]?.getD 0 := by
  induction k with
  | zero => simp [interior]
  | succ k ih => rw [sum_range_succ,interior,ih]

theorem table_spec (n i : ℕ) (hi : i < n) :
    ((table n)[i]?.getD 0:ℚ) = scaled (n-(i+1)) := by
  induction n generalizing i with
  | zero => omega
  | succ n ih =>
    cases i with
    | succ i =>
      rw [table]
      change ((table n)[i]?.getD 0:ℚ) = _
      rw [ih i (by omega),Nat.succ_sub_succ_eq_sub]
    | zero =>
      rw [table]
      change ((-((n:ℤ)+1) * coefficient n - interior n (table n) n:ℤ):ℚ) = _
      have he : (interior n (table n) n:ℚ) =
          ∑ i ∈ range n, (mult n i:ℚ) * (coefficient i:ℚ) * scaled (n-(i+1)) := by
        rw [interior_eq,Int.cast_sum]
        apply sum_congr rfl
        intro i hi
        have hk := mem_range.mp hi
        rw [multiplier_eq hk,Int.cast_mul,Int.cast_mul,Int.cast_natCast,ih i hk]
      rw [Int.cast_sub,he,Int.cast_mul,Int.cast_neg,Int.cast_add,
        Int.cast_one,Int.cast_natCast,Nat.add_sub_cancel]
      exact sub_eq_of_eq_add ((scaled_convolution n).symm)

theorem entry_eq (n : ℕ) :
    (entry (n+1):ℚ) = ((2*(n+1)).factorial:ℚ) * Spectrum.traceCoeff 1 n := by
  have he := table_spec (n+1) 0 (Nat.succ_pos n)
  rw [Nat.add_sub_cancel] at he
  unfold entry
  rw [table] at he ⊢
  exact he

end SuperZeta.Moments
#print axioms SuperZeta.Moments.multiplier_eq
#print axioms SuperZeta.Moments.interior_eq
#print axioms SuperZeta.Moments.table_spec
#print axioms SuperZeta.Moments.entry_eq
