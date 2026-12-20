import DottieRecursive

/-!
A finite upper triangular realization of H[w]/(w^N).
The full matrix ring need not commute with w. The painted coefficients do.
-/
noncomputable section
namespace FieldTarget.Spire.Orders

abbrev RingN (N : ℕ) := Matrix (Fin N) (Fin N) H

def term (N k : ℕ) (x : H) : RingN N :=
  Matrix.of fun i j => if i.val + k = j.val then x else 0

def W (N : ℕ) := term N 1 1
def put (N : ℕ) (x : H) := term N 0 x

theorem times (N k l : ℕ) (x y : H) :
    term N k x * term N l y = term N (k+l) (x*y) := by
  ext i j : 1
  rw [Matrix.mul_apply]
  by_cases h : i.val+k < N
  · let m : Fin N := ⟨i.val+k,h⟩
    rw [Finset.sum_eq_single_of_mem m (Finset.mem_univ _)]
    · simp [term,m,Nat.add_assoc]
    · intro b _ hb
      have hn : i.val+k ≠ b.val := fun he => hb (Fin.ext he.symm)
      simp [term,hn]
  · have hh : i.val+(k+l) ≠ j.val := by omega
    rw [Finset.sum_eq_zero]
    · simp [term,hh]
    · intro b _
      have hn : i.val+k ≠ b.val := by omega
      simp [term,hn]

theorem scalar (N : ℕ) (x : H) : put N x = Matrix.scalar (Fin N) x := by
  ext i j : 1
  simp [put,term,Matrix.scalar_apply,Matrix.diagonal_apply,Fin.ext_iff]

theorem term_one (N : ℕ) : term N 0 1 = 1 := by
  change put N 1 = _
  rw [scalar,map_one]

theorem central (N k : ℕ) (x : H) : Commute (W N) (term N k x) := by
  change term N 1 1 * term N k x = term N k x * term N 1 1
  rw [times,times,one_mul,mul_one,Nat.add_comm]

theorem raised (N k : ℕ) : W N ^ k = term N k 1 := by
  induction k with
  | zero => rw [pow_zero,term_one]
  | succ k ih => rw [pow_succ,ih,W,times,one_mul]

theorem term_zero_iff (N k : ℕ) (x : H) :
    term N k x = 0 ↔ N ≤ k ∨ x = 0 := by
  constructor
  · intro h
    by_cases hn : N ≤ k
    · exact Or.inl hn
    right
    let i : Fin N := ⟨0,by omega⟩
    let j : Fin N := ⟨k,by omega⟩
    have e := congrArg (fun m : RingN N => m i j) h
    simpa [term,i,j] using e
  · intro h
    ext i j : 1
    rcases h with h|h
    · have ne : i.val+k ≠ j.val := by omega
      simp [term,ne]
    · simp [term,h]

theorem exact_order (N k : ℕ) : W N ^ k = 0 ↔ N ≤ k := by
  simp [raised,term_zero_iff]

theorem charge (N k : ℕ) (x : H) : (W N * put N x)^k = term N k (x^k) := by
  induction k with
  | zero => rw [pow_zero,pow_zero,term_one]
  | succ k ih =>
    rw [pow_succ,ih,W,put,times N 1 0,one_mul,Nat.add_zero,times,pow_succ]

theorem charged_order (N k : ℕ) (x : H) (hx : x ≠ 0) :
    (W N * put N x)^k = 0 ↔ N ≤ k := by
  simp [charge,term_zero_iff,pow_ne_zero k hx]

theorem charge_sign (N k : ℕ) (x : H) (hx : x^k = -1) :
    (W N * put N x)^k = -(W N ^ k) := by
  rw [charge,raised,hx]
  ext i j : 1
  simp [term]
  split <;> simp

def root (k : ℕ) : H := Quaternion.ofComplex (Complex.exp ((Real.pi:ℂ) * Complex.I / k))

theorem root_power {k : ℕ} (hk : 0 < k) : root k ^ k = -1 := by
  have hp : (k:ℂ) ≠ 0 := by exact_mod_cast hk.ne'
  rw [root,← map_pow,← Complex.exp_natCast_mul,mul_div_cancel₀ _ hp,Complex.exp_pi_mul_I,map_neg,map_one]

theorem first_survivor {k : ℕ} (hk : 0 < k) :
    (W k * put k (root k))^k = 0 ∧
    (W (k+1) * put (k+1) (root k))^k = -(W (k+1)^k) ∧
    -(W (k+1)^k) ≠ 0 := by
  refine ⟨?_,charge_sign _ _ _ (root_power hk),?_⟩
  · rw [charge_sign _ _ _ (root_power hk),(exact_order k k).mpr le_rfl,neg_zero]
  · simp [ne_eq,exact_order]

theorem mixed_product (N : ℕ) (x y : H) :
    (W N * put N x) * (W N * put N y) = term N 2 (x*y) := by
  simp [W,put,times]

theorem turn_sign {k : ℕ} (hk : 0 < k) (L p : H) :
    root k ^ k * L * p = -L * p := by rw [root_power hk,neg_one_mul]

#print axioms first_survivor
#print axioms times
#print axioms central
#print axioms exact_order
#print axioms charged_order
#print axioms charge_sign
end FieldTarget.Spire.Orders
