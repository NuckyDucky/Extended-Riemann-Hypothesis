import LiuOpposite

/-!
The opposite residue in the degree-24 cylinder.
The sign of traceMark is that of −D′/D. The translation matrix uses −2 times it.
The bad-prime formulas below start from the indicated inertia traces.
-/
namespace FieldTarget.LiuBalanced
open CylinderWeilTrace PrimeHorn

def chi4 (r : ZMod 12) : ℤ := if r = 1 ∨ r = 5 then 1 else -1
def chi3 (r : ZMod 12) : ℤ := if r = 1 ∨ r = 7 then 1 else -1
def traceMark (g : RootPerm) (r : ZMod 12) (k : ℕ) : ℤ :=
  if r ^ k = 11 then 4 * s3StandardTrace (g ^ k) else 0

theorem opposite (g : RootPerm) (r : ZMod 12) (k : ℕ) :
    (if r ^ k = 11 then -8 * s3StandardTrace (g ^ k) else 0) =
      -2 * traceMark g r k := by
  unfold traceMark
  split <;> ring

theorem matrix_trace (g h : LiuTriangles.G) :
    LiuOpposite.B g h =
      -2 * (traceMark (g.1⁻¹ * h.1) (↑(g.2⁻¹ * h.2)) 1 : ℝ) := by
  rw [LiuOpposite.residue,traceMark,pow_one,pow_one]
  split <;> norm_num
  ring

/-- Read the two quadratic characters on the unit residues only. -/
theorem paired (g : RootPerm) (r : ZMod 12) (hr : r^2 = 1) (k : ℕ) :
    let a := chi4 (r^k)
    let b := chi3 (r^k)
    let t := s3StandardTrace (g^k)
    (1 + a*b - a - b)*t = traceMark g r k ∧
      -2*(1 + a*b + a + b)*t = powerMark g r k := by
  have tab : ∀ s : ZMod 12, s^2 = 1 →
      1 + chi4 s * chi3 s - chi4 s - chi3 s = (if s = 11 then 4 else 0) ∧
      1 + chi4 s * chi3 s + chi4 s + chi3 s = (if s = 1 then 4 else 0) := by
    decide +kernel
  obtain ⟨h₁,h₂⟩ := tab (r^k) (by rw [← pow_mul,mul_comm,pow_mul,hr,one_pow])
  dsimp only
  rw [h₁,h₂,traceMark,powerMark]
  constructor <;> split <;> ring

theorem even_zero (g : RootPerm) (r : ZMod 12) (hr : r^2 = 1) (j : ℕ) :
    traceMark g r (2*j) = 0 := by
  rw [traceMark,pow_mul,hr,one_pow,ite_eq_right (by decide)]

def cubeMark (g : RootPerm) (r : ZMod 12) (j : ℕ) : ℤ :=
  if r^j = 11 then 4 * (1 + (Equiv.Perm.sign (g^j) : ℤ)) else 0

theorem cube (g : RootPerm) (r : ZMod 12) (hr : r^2 = 1) (j : ℕ) :
    traceMark g r (3*j) = cubeMark g r j := by
  have h : ∀ a : RootPerm, s3StandardTrace (a^3) =
      1 + (Equiv.Perm.sign a : ℤ) := by decide +kernel
  have he : (r^j)^2 = 1 := by rw [← pow_mul,mul_comm,pow_mul,hr,one_pow]
  rw [traceMark,cubeMark,mul_comm 3 j,pow_mul,pow_mul,h,
    show (r^j)^3 = r^j by rw [pow_succ,he,one_mul]]

private theorem coprimeSix (k : ℕ) : k.Coprime 6 ↔ ¬ 2 ∣ k ∧ ¬ 3 ∣ k := by
  have h₂ : Nat.Prime 2 := by decide
  have h₃ : Nat.Prime 3 := by decide
  rw [show 6 = 2*3 by decide,Nat.coprime_mul_iff_right]
  exact and_congr
    ⟨fun h ↦ h₂.coprime_iff_not_dvd.mp h.symm, fun h ↦ (h₂.coprime_iff_not_dvd.mpr h).symm⟩
    ⟨fun h ↦ h₃.coprime_iff_not_dvd.mp h.symm, fun h ↦ (h₃.coprime_iff_not_dvd.mpr h).symm⟩

theorem subtract_cubes (g : RootPerm) (r : ZMod 12) (hr : r^2 = 1) (k : ℕ) :
    traceMark g r k - (if 3 ∣ k then cubeMark g r (k/3) else 0) =
      if k.Coprime 6 then traceMark g r 1 else 0 := by
  simp only [coprimeSix]
  by_cases hc : 3 ∣ k
  · obtain ⟨j,rfl⟩ := hc
    rw [cube g r hr]
    simp
  rw [ite_eq_right hc,sub_zero]
  by_cases he : 2 ∣ k
  · rw [ite_eq_right (fun h => h.1 he)]
    obtain ⟨j,rfl⟩ := he
    exact even_zero g r hr j
  rw [ite_eq_left ⟨he,hc⟩]
  have h₆ : ∀ a : RootPerm, a^6 = 1 := by decide +kernel
  have hr₆ : r^6 = 1 := by rw [show 6 = 2*3 by decide,pow_mul,hr,one_pow]
  have h₅ : ∀ a : RootPerm, s3StandardTrace (a^5) = s3StandardTrace a := by decide +kernel
  have hr₅ : r^5 = r := by rw [show 5 = 2*2+1 by decide,pow_succ,pow_mul,hr,one_pow,one_mul]
  unfold traceMark
  rw [pow_eq_pow_mod k hr₆,pow_eq_pow_mod k (h₆ g)]
  rcases (show k%6 = 1 ∨ k%6 = 5 by omega) with h|h
  · rw [h]
  · rw [h,h₅,hr₅,pow_one,pow_one]

theorem first_tail (k : ℕ) (hk : 1 < k) (hc : k.Coprime 6) : 5 ≤ k := by
  rw [coprimeSix] at hc
  omega

/-- At 23 the invariant line has trace 1. At 2 and 3 use a three-cycle.
Only the two unramified twists contribute at 2 and 3. -/
def badMark (at23 : Bool) (k : ℕ) : ℤ :=
  (1 - (if 2 ∣ k then 1 else -1)) * (if at23 then 2 else if 3 ∣ k then 2 else -1)

theorem bad_even (at23 : Bool) (j : ℕ) : badMark at23 (2*j) = 0 := by
  simp [badMark]

theorem bad_subtract_cubes (at23 : Bool) (k : ℕ) :
    badMark at23 k - (if 3 ∣ k ∧ ¬ 2 ∣ (k/3) then 4 else 0) =
      if k.Coprime 6 then badMark at23 1 else 0 := by
  simp only [coprimeSix,badMark]
  cases at23 <;> by_cases h₂ : 2 ∣ k <;> by_cases h₃ : 3 ∣ k <;>
    by_cases h₆ : 6 ∣ k <;> norm_num [h₂,h₃,h₆] <;> omega

theorem conductor_products :
    23 * (23 * 12^2) = (23 * 4^2) * (23 * 3^2) ∧ 23 * (23 * 12^2) = 76176 := by
  decide +kernel

end FieldTarget.LiuBalanced
#print axioms FieldTarget.LiuBalanced.opposite
#print axioms FieldTarget.LiuBalanced.matrix_trace
#print axioms FieldTarget.LiuBalanced.paired
#print axioms FieldTarget.LiuBalanced.even_zero
#print axioms FieldTarget.LiuBalanced.cube
#print axioms FieldTarget.LiuBalanced.subtract_cubes
#print axioms FieldTarget.LiuBalanced.first_tail
#print axioms FieldTarget.LiuBalanced.bad_even
#print axioms FieldTarget.LiuBalanced.bad_subtract_cubes
#print axioms FieldTarget.LiuBalanced.conductor_products
