import TiltRead31
import Mathlib.Data.Nat.GCD.Prime

noncomputable section
namespace E31.PairedArea
open S3Windows FieldTarget.CylinderThesis.Ellipse
open FieldTarget.CylinderThesis.Ellipse.Product

def row (n : ℕ) : ℝ × ℝ := (Λ false n, Λ true n)
def diagRow (z : ℝ × ℝ) := (z.1,z.1)
def traceRow (L : ℝ) (g : G) : ℝ × ℝ := ((1+(parity g:ℝ))*L,-(paint g:ℝ)*L)

theorem trace_step (g : G) (k : ℕ) (L : ℝ) :
    traceRow L (baseAt g (k*3)) = diagRow (traceRow L (baseAt g k)) ∧
    (traceRow L (baseAt g (k*2)) = traceRow L (baseAt g k) ∨
      (traceRow L (baseAt g k) = diagRow (traceRow L (baseAt g k)) ∧
       traceRow L (baseAt g (k*2)) = diagRow (traceRow L (baseAt g (k*2))))) := by
  have h₂ : 2 ∣ k*3 ↔ 2 ∣ k := by omega
  have h₃ : 3 ∣ k*2 ↔ 3 ∣ k := by omega
  have hc : 3 ∣ k*3 := by omega
  have hd : 2 ∣ k*2 := by omega
  have he : paint e = -2 := by decide
  have hm : paint (true,0) = 0 := by decide
  have hp : parity e = 1 := by decide
  have hq : parity (true,0) = -1 := by decide
  have hr : parity (false,1) = 1 := by decide
  rcases paint_values g with h|h|h <;> by_cases h2 : 2 ∣ k <;> by_cases h3 : 3 ∣ k <;>
    norm_num [traceRow,diagRow,baseAt,mirrorAt,turnAt,h,h₂,h₃,hc,hd,h2,h3,he,hm,hp,hq,hr]

theorem row_regular {p : ℕ} {g : G} (hp : p.Prime) (hg : Rule (p:ℤ) g)
    {j : ℕ} (hj : 0 < j) :
    row (p^j) = traceRow (Real.log p) (baseAt g j) := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hj.ne'
  unfold row Λ traceRow
  rw [EllipseInverse30.mass_log hp hg,EllipseInverse30.regular_log hp hg]

theorem row_bad {j : ℕ} (hj : 0 < j) :
    row (23^j) = (Real.log 23,Real.log 23) := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hj.ne'
  unfold row Λ
  rw [EllipseInverse30.at_23,EllipseInverse30.at_23]

theorem row_composite {a b : ℕ} (ha : 1 < a) (hb : 1 < b) (hc : a.Coprime b)
    {j : ℕ} (hj : 0 < j) : row ((a*b)^j) = (0,0) := by
  rw [mul_pow]
  have he := (hc.pow_left j).pow_right j
  have h₀ := coprime_zero 0 (one_lt_pow₀ ha hj.ne') (one_lt_pow₀ hb hj.ne') he
  have h₁ := coprime_zero 1 (one_lt_pow₀ ha hj.ne') (one_lt_pow₀ hb hj.ne') he
  unfold delta at h₀ h₁
  exact Prod.ext (show Λ false _ = 0 by linarith) (show Λ true _ = 0 by linarith)

theorem row_step (n : ℕ) :
    row (n^3) = diagRow (row n) ∧
    (row (n^2) = row n ∨
      (row n = diagRow (row n) ∧ row (n^2) = diagRow (row (n^2)))) := by
  induction n using Nat.recOnPosPrimePosCoprime with
  | zero => simp [row,diagRow,Λ,Scott.EllipseLog.weighted]
  | one => simp [row,diagRow,Λ,Scott.EllipseLog.weighted]
  | prime_pow p j hp hj =>
    rw [← pow_mul,← pow_mul]
    by_cases h : p = 23
    · subst p
      rw [row_bad (by positivity),row_bad hj,row_bad (by positivity)]
      exact ⟨rfl,Or.inl rfl⟩
    obtain ⟨g,hg⟩ := regular hp h
    rw [row_regular hp hg (by positivity),row_regular hp hg hj,row_regular hp hg (by positivity)]
    exact trace_step g j (Real.log p)
  | coprime a b ha hb hc _ _ =>
    have h := row_composite ha hb hc (show 0 < 1 by decide)
    rw [pow_one] at h
    rw [row_composite ha hb hc (by decide),h,row_composite ha hb hc (by decide)]
    exact ⟨rfl,Or.inl rfl⟩

theorem cube_mass (n : ℕ) : Λ false (n^3) = Λ false n := congrArg Prod.fst (row_step n).1
theorem cube_signed (n : ℕ) : Λ true (n^3) = Λ false n := congrArg Prod.snd (row_step n).1

theorem cube_delta (θ : ℝ) (n : ℕ) : delta θ (n^3) = (1-θ)*Λ false n := by
  rw [delta,cube_mass,cube_signed]
  ring

theorem row_perm (n : ℕ) :
    (row n = row (n^2) ∧ row (n^6) = row (n^3)) ∨
    (row n = row (n^3) ∧ row (n^6) = row (n^2)) := by
  have h6 : row (n^6) = diagRow (row (n^2)) := by
    rw [show (6:ℕ) = 2*3 by decide,pow_mul]
    exact (row_step _).1
  rw [h6,(row_step n).1]
  rcases (row_step n).2 with h|⟨h,j⟩
  · exact Or.inl ⟨h.symm,congrArg diagRow h⟩
  exact Or.inr ⟨h,j.symm⟩

theorem row_multiset (n : ℕ) :
    ({row n,row (n^6)} : Multiset (ℝ × ℝ)) = {row (n^2),row (n^3)} := by
  rcases row_perm n with ⟨a,b⟩|⟨a,b⟩
  · rw [a,b]
  rw [a,b]
  exact Multiset.cons_swap _ _ _

theorem all_tests {α : Type*} [AddCommSemigroup α] (f : ℝ → ℝ → α) (n : ℕ) :
    f (Λ false n) (Λ true n) + f (Λ false (n^6)) (Λ true (n^6)) =
    f (Λ false (n^2)) (Λ true (n^2)) + f (Λ false (n^3)) (Λ true (n^3)) := by
  let F := Function.uncurry f
  change F (row n) + F (row (n^6)) = F (row (n^2)) + F (row (n^3))
  rcases row_perm n with ⟨a,b⟩|⟨a,b⟩
  · rw [a,b]
  rw [a,b,add_comm]

theorem row_switch (n : ℕ) :
    ∃ q : ℕ, (q = 2 ∨ q = 3) ∧
      ∀ j k : ℕ, 0 < j → 0 < k → (q ∣ j ↔ q ∣ k) → row (n^j) = row (n^k) := by
  induction n using Nat.recOnPosPrimePosCoprime with
  | zero =>
    refine ⟨2,Or.inl rfl,fun j k hj hk _ => ?_⟩
    rw [zero_pow hj.ne',zero_pow hk.ne']
  | one => exact ⟨2,Or.inl rfl,fun _ _ _ _ _ => by simp⟩
  | coprime a b ha hb hc _ _ =>
    exact ⟨2,Or.inl rfl,fun _ _ hj hk _ =>
      (row_composite ha hb hc hj).trans (row_composite ha hb hc hk).symm⟩
  | prime_pow p i hp hi =>
    by_cases h : p = 23
    · subst p
      refine ⟨2,Or.inl rfl,fun j k hj hk _ => ?_⟩
      rw [← pow_mul,← pow_mul,row_bad (Nat.mul_pos hi hj),row_bad (Nat.mul_pos hi hk)]
    obtain ⟨g,hg⟩ := regular hp h
    refine ⟨if paint g = 0 then 2 else 3,by split <;> simp,fun j k hj hk hq => ?_⟩
    rw [← pow_mul,← pow_mul,row_regular hp hg (Nat.mul_pos hi hj),
      row_regular hp hg (Nat.mul_pos hi hk)]
    by_cases hm : paint g = 0
    · rw [ite_eq_left hm] at hq
      norm_num [baseAt,hm,mirrorAt,Nat.prime_two.dvd_mul,hq]
    rw [ite_eq_right hm] at hq
    simp only [baseAt,ite_eq_right hm,turnAt,Nat.prime_three.dvd_mul,hq]

theorem row_gcd_six (n : ℕ) {k : ℕ} (hk : 0 < k) :
    row (n^k) = row (n^(k.gcd 6)) := by
  obtain ⟨q,hq,H⟩ := row_switch n
  have hd : q ∣ 6 := by rcases hq with rfl|rfl <;> decide
  exact H _ _ hk (Nat.gcd_pos_of_pos_left _ hk) (by simp [Nat.dvd_gcd_iff,hd])

theorem row_lattice (n : ℕ) {j k : ℕ} (hj : 0 < j) (hk : 0 < k) :
    ({row (n^j),row (n^k)} : Multiset (ℝ × ℝ)) =
      {row (n^(j.gcd k)),row (n^(j.lcm k))} := by
  obtain ⟨q,hq,H⟩ := row_switch n
  have hp : Nat.Prime q := by rcases hq with rfl|rfl <;> decide
  have hg := Nat.gcd_pos_of_pos_left k hj
  have hl := Nat.lcm_pos hj hk
  by_cases h : q ∣ j
  · rw [H _ _ hj hl (by simp [hp.dvd_lcm,h]),H _ _ hk hg (by simp [Nat.dvd_gcd_iff,h])]
    exact Multiset.cons_swap _ _ _
  rw [H _ _ hj hg (by simp [Nat.dvd_gcd_iff,h]),H _ _ hk hl (by simp [hp.dvd_lcm,h])]

def U3 (f : ℕ → ℝ) (n : ℕ) := f (n^3)
def combination (a b : ℝ) (n : ℕ) := a*Λ false n + b*Λ true n

theorem U3_combination (a b : ℝ) : U3 (combination a b) = fun n => (a+b)*Λ false n := by
  funext n
  rw [U3,combination,cube_mass,cube_signed,add_mul]

theorem U3_projection (a b : ℝ) : U3 (U3 (combination a b)) = U3 (combination a b) := by
  rw [U3_combination]
  funext n
  simp only [U3,cube_mass]

theorem U3_kernel (a b : ℝ) :
    U3 (combination a b) = 0 ↔ ∃ t : ℝ, combination a b = fun n => t*delta 1 n := by
  constructor
  · intro h
    rw [U3_combination] at h
    have hh := congrFun h (23^1)
    change (a+b)*Λ false (23^1) = 0 at hh
    unfold Λ at hh
    rw [EllipseInverse30.at_23 false 0] at hh
    have he := (mul_eq_zero.mp hh).resolve_right (Real.log_pos (by norm_num)).ne'
    refine ⟨a,?_⟩
    funext n
    unfold combination delta
    linear_combination Λ true n * he
  rintro ⟨t,ht⟩
  rw [ht]
  funext n
  simp [U3,cube_delta]

theorem det_sum (θ : ℝ) (n : ℕ) :
    det θ n + det θ (n^6) = det θ (n^2) + det θ (n^3) := by
  simp only [det_all]
  exact all_tests (fun x y => -(x-θ*y)^2) n

theorem energy_sum (θ : ℝ) (f : ℝ → ℝ) (n : ℕ) :
    f (negArea θ n) + f (negArea θ (n^6)) =
    f (negArea θ (n^2)) + f (negArea θ (n^3)) := by
  simp only [negArea_eq]
  exact all_tests (fun x y => f ((x-θ*y)^2)) n

theorem root_power_sum (θ : ℝ) (k n : ℕ) :
    (Real.sqrt (negArea θ n))^k + (Real.sqrt (negArea θ (n^6)))^k =
    (Real.sqrt (negArea θ (n^2)))^k + (Real.sqrt (negArea θ (n^3)))^k :=
  energy_sum θ (fun t => (Real.sqrt t)^k) n

#print axioms row_switch
#print axioms row_gcd_six
#print axioms row_lattice
#print axioms U3_combination
#print axioms U3_projection
#print axioms U3_kernel
#print axioms det_sum
#print axioms energy_sum
#print axioms root_power_sum
#print axioms trace_step
#print axioms row_regular
#print axioms row_bad
#print axioms row_composite
#print axioms row_step
#print axioms cube_mass
#print axioms cube_signed
#print axioms cube_delta
#print axioms row_perm
#print axioms row_multiset
#print axioms all_tests
end E31.PairedArea


