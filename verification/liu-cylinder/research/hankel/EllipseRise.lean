import EllipseCycle

/-!
The unsigned coordinate of the same lattice walk. Off a multiple of q, every
step adds the starting mass to the weighted count. When the difference returns,
both raw counts have risen by exactly the same amount.
-/
noncomputable section
namespace FieldTarget.CylinderThesis.Ellipse

def mass (n : ℤ) : ℤ := reps A n + 2 * reps B n
def rise (q n : ℤ) : ℤ := mass (q*n) - mass n

theorem mass_step {q : ℤ} (hq : q ≠ 0) (h : Balance q) (n : ℤ) :
    rise q (q*n) = rise q n := by
  obtain ⟨h1,h2⟩ := h (q*n)
  rw [(overlap_count q hq A (A_scale q) n).1] at h1
  rw [(overlap_count q hq B (B_scale q) n).1] at h2
  unfold rise mass
  linear_combination h1 + 2*h2

theorem mass_away {q n : ℤ} (hq : q ≠ 0) (h : Balance q) (hn : ¬q ∣ n) :
    rise q n = mass n := by
  obtain ⟨h1,h2⟩ := h n
  rw [(overlap_count q hq A (A_scale q) n).2 hn] at h1
  rw [(overlap_count q hq B (B_scale q) n).2 hn] at h2
  unfold rise mass
  omega

theorem mass_iter {q : ℤ} (hq : q ≠ 0) (h : Balance q) (n : ℤ) (k : ℕ) :
    mass (q^k*n) = mass n + (k:ℤ)*rise q n ∧ rise q (q^k*n) = rise q n := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ',mul_assoc,mass_step hq h,ih.2,Nat.cast_succ]
    have h₁ := ih.1
    have h₂ := ih.2
    unfold rise at h₂
    constructor
    · rw [add_mul,one_mul,←add_assoc,←h₁]
      unfold rise
      omega
    · rfl

theorem mass_ray {q n : ℤ} (hq : q ≠ 0) (h : Balance q) (hn : ¬q ∣ n) (k : ℕ) :
    mass (q^k*n) = ((k:ℤ)+1)*mass n := by
  rw [(mass_iter hq h n k).1,mass_away hq h hn]
  ring

theorem lifting {q : ℤ} (hq : q ≠ 0) (h : Balance q) (n : ℤ) :
    reps A (q^3*n) = reps A n + rise q n ∧
    reps B (q^3*n) = reps B n + rise q n := by
  have hm := (mass_iter hq h n 3).1
  have hd := returns hq h n
  unfold mass at hm
  unfold diff at hd
  norm_num at hm
  constructor <;> linarith only [hm,hd]

theorem full_turn {q n : ℤ} (hq : q ≠ 0) (h : Balance q) (hn : ¬q ∣ n) (k : ℕ) :
    reps A (q^(k+3)*n) = reps A (q^k*n) + mass n ∧
    reps B (q^(k+3)*n) = reps B (q^k*n) + mass n := by
  rw [Nat.add_comm,pow_add,mul_assoc]
  simpa only [(mass_iter hq h n k).2,mass_away hq h hn] using lifting hq h (q^k*n)

theorem ray_coordinates {q n : ℤ} (hq : q ≠ 0) (h : Balance q) (hn : ¬q ∣ n) (k : ℕ) :
    3*reps A (q^k*n) = ((k:ℤ)+1)*mass n+2*diff (q^k*n) ∧
    3*reps B (q^k*n) = ((k:ℤ)+1)*mass n-diff (q^k*n) := by
  rw [← mass_ray hq h hn k]
  unfold mass diff
  omega

theorem slope_two (n : ℤ) : reps A (8*n) = reps A n + rise 2 n ∧
    reps B (8*n) = reps B n + rise 2 n := lifting (by decide) two_balance n

#print axioms mass_step
#print axioms mass_ray
#print axioms lifting
#print axioms full_turn
#print axioms ray_coordinates
#print axioms slope_two
end FieldTarget.CylinderThesis.Ellipse
