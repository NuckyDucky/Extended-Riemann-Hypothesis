import TiltRead31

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
