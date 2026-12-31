import TiltRead31
noncomputable section
namespace E31.PairedArea
open S3Windows FieldTarget.CylinderThesis.Ellipse

def S (p : ℕ) : ℝ :=
  if p=23 then 0 else (hits (power (byCylinder p) 1) (true,0) : ℝ) * Real.log p / 6

def R (θ : ℝ) (p j : ℕ) := Real.sqrt (negArea θ (p^j))

theorem six_table : ∀ g : G,
    hits (power g 3) e = hits (power g 1) e + 2*hits (power g 1) (false,1) ∧
    hits (power g 2) e = hits (power g 1) e + 3*hits (power g 1) (true,0) ∧
    hits (power g 6) e = 6 ∧
    hits (power g 1) e + 2*hits (power g 1) (false,1) + 3*hits (power g 1) (true,0) = 6 := by
  simp only [G,Prod.forall]
  decide

theorem I_hits {p : ℕ} (hp : p.Prime) (h : p ≠ 23) (k : ℕ) :
    I (p^(k+1)) = (hits (power (byCylinder p) (k+1)) e:ℝ)*Real.log p/6 := by
  rw [field_read hp,fieldCoefficient,if_neg h]

theorem T_hits {p : ℕ} (hp : p.Prime) (h : p ≠ 23) (k : ℕ) :
    T (p^(k+1)) = (hits (power (byCylinder p) (k+1)) (false,1):ℝ)*Real.log p/6 := by
  unfold T
  rw [← paired_first,hit_reading hp h]

theorem I_powers {p : ℕ} (hp : p.Prime) (h : p ≠ 23) :
    I (p^3)-I p = 2*T p ∧ I (p^2)-I p = 3*S p ∧ I (p^6) = Real.log p ∧
    3*S p = Real.log p - I p - 2*T p := by
  have hi := I_hits hp h 0
  have ht := T_hits hp h 0
  rw [pow_one] at hi ht
  obtain ⟨ha,hb,hc,hd⟩ := six_table (byCylinder p)
  have hd' := congrArg (fun z : ℤ => (z:ℝ)) hd
  push_cast at hd'
  rw [I_hits hp h 2,I_hits hp h 1,I_hits hp h 5,hi,ht,S,if_neg h]
  norm_num only [Nat.reduceAdd]
  rw [ha,hb,hc]
  push_cast
  refine ⟨by ring,by ring,by ring,?_⟩
  linear_combination (Real.log p/6)*hd'

theorem T_powers {p : ℕ} (hp : p.Prime) :
    T (p^2) = T p ∧ T (p^3) = 0 ∧ T (p^6) = 0 := by
  have ht := turn_read hp 0
  rw [pow_one] at ht
  rw [turn_read hp 1,turn_read hp 2,turn_read hp 5,ht]
  norm_num

theorem reader (θ : ℝ) (hl : -2 ≤ θ) (hu : θ ≤ 1) (p j : ℕ) :
    R θ p j = 2*(1-θ)*I (p^j) + 2*(2+θ)*T (p^j) := by
  rw [R,absolute_read,abs_of_nonneg (by linarith : 0 ≤ 1-θ),
    abs_of_nonneg (by linarith : 0 ≤ 2+θ)]

theorem power_gaps {p : ℕ} (hp : p.Prime) (h : p ≠ 23)
    (θ : ℝ) (hl : -2 ≤ θ) (hu : θ ≤ 1) :
    R θ p 1 - R θ p 3 = 6*θ*T p ∧
    R θ p 2 - R θ p 1 = 6*(1-θ)*S p ∧
    R θ p 6 = 2*(1-θ)*Real.log p := by
  obtain ⟨ha,hb,hc,_⟩ := I_powers hp h
  obtain ⟨hd,he,hf⟩ := T_powers hp
  simp only [reader θ hl hu,pow_one,hd,he,hf,hc,sub_eq_iff_eq_add.mp ha,sub_eq_iff_eq_add.mp hb]
  exact ⟨by ring,by ring,by ring⟩

theorem recover_three {p : ℕ} (hp : p.Prime) (h : p ≠ 23)
    (θ : ℝ) (hl : -2 ≤ θ) (hu : θ < 1) (hne : θ ≠ 0) :
    let t := (R θ p 1 - R θ p 3)/(6*θ)
    let s := (R θ p 2 - R θ p 1)/(6*(1-θ))
    t = T p ∧ s = S p ∧ Real.log p - 2*t - 3*s = I p := by
  obtain ⟨ha,hb,_⟩ := power_gaps hp h θ hl hu.le
  have hx : 1-θ ≠ 0 := by linarith
  dsimp only
  rw [ha,hb,mul_div_cancel_left₀ _ (by positivity : 6*(1-θ) ≠ 0),
    mul_div_cancel_left₀ _ (mul_ne_zero (by norm_num) hne)]
  exact ⟨rfl,rfl,by linarith [(I_powers hp h).2.2.2]⟩

theorem ramified_reader (θ : ℝ) (j : ℕ) :
    R θ 23 (j+1) = |1-θ| * Real.log 23 ∧
    I (23^(j+1)) = Real.log 23 / 2 ∧ T (23^(j+1)) = 0 ∧ S 23 = 0 := by
  have h : 0 ≤ Real.log 23 := Real.log_nonneg (by norm_num)
  rw [R,negArea_eq,at_23,Real.sqrt_sq_eq_abs,abs_mul,abs_of_nonneg h]
  unfold I T S Λ
  rw [EllipseInverse30.at_23,EllipseInverse30.at_23,if_pos rfl]
  exact ⟨rfl,by ring,by ring,rfl⟩

#print axioms six_table
#print axioms I_hits
#print axioms T_hits
#print axioms I_powers
#print axioms T_powers
#print axioms reader
#print axioms power_gaps
#print axioms recover_three
#print axioms ramified_reader
end E31.PairedArea
