import EllipseTransfer

/-!
Principal and nonprincipal primes give the two possible lattice transfers at
an odd prime away from 23. No choice of ideal class representatives is needed:
the coordinates (x,y) give both matrices, including the term with target B.
-/
noncomputable section
namespace FieldTarget.CylinderThesis.Ellipse

def Principal (p : ℤ) : Prop := ∀ n : ℤ,
    reps A (p*n) + (common p A n).ncard = reps A n + reps A n ∧
    reps B (p*n) + (common p B n).ncard = reps B n + reps B n

theorem primitive {p : ℤ} (hp : Prime p) {Q : Grid → ℤ}
    (hd : ∀ v, Q (scale p v) = p^2*Q v) {x y : ℤ} (h : Q (x,y) = p)
    (hx : p ∣ x) (hy : p ∣ y) : False := by
  obtain ⟨u,rfl⟩ := hx
  obtain ⟨v,rfl⟩ := hy
  change Q (scale p (u,v)) = p at h
  rw [hd,sq,mul_assoc] at h
  exact hp.not_dvd_one ⟨Q (u,v),mul_left_cancel₀ hp.ne_zero (by rw [mul_one,h])⟩

theorem sepA {p x y : ℤ} (hp : Prime p) (h23 : ¬p ∣ 23) (h : A (x,y) = p) :
    ¬p ∣ y ∧ ¬p ∣ 2*x+y := by
  have hy : ¬p ∣ y := by
    intro he
    have hxx : p ∣ x^2 := by
      rw [show x^2 = p - (x+6*y)*y by simp only [A] at h; linear_combination h]
      exact dvd_sub (dvd_refl _) (dvd_mul_of_dvd_right he _)
    exact primitive hp (A_scale p) h (hp.dvd_of_dvd_pow hxx) he
  refine ⟨hy,fun he => ?_⟩
  have hv : p ∣ 23*y^2 := by
    rw [show 23*y^2 = 4*p - (2*x+y)^2 by simp only [A] at h; linear_combination 4*h]
    exact dvd_sub (dvd_mul_left _ _) (dvd_pow he (by decide))
  exact hy (hp.dvd_of_dvd_pow ((hp.dvd_or_dvd hv).resolve_left h23))

theorem sepB {p x y : ℤ} (hp : Prime p) (h2 : ¬p ∣ 2) (h23 : ¬p ∣ 23)
    (h : B (x,y) = p) : ¬p ∣ y ∧ ¬p ∣ 4*x+y ∧ ¬p ∣ x^2+2*x*y-y^2 := by
  have hy : ¬p ∣ y := by
    intro he
    have hxx : p ∣ 2*x^2 := by
      rw [show 2*x^2 = p - (x+3*y)*y by simp only [B] at h; linear_combination h]
      exact dvd_sub (dvd_refl _) (dvd_mul_of_dvd_right he _)
    exact primitive hp (B_scale p) h (hp.dvd_of_dvd_pow ((hp.dvd_or_dvd hxx).resolve_left h2)) he
  refine ⟨hy,fun he => ?_,fun he => ?_⟩
  · have hv : p ∣ 23*y^2 := by
      rw [show 23*y^2 = 8*p - (4*x+y)^2 by simp only [B] at h; linear_combination 8*h]
      exact dvd_sub (dvd_mul_left _ _) (dvd_pow he (by decide))
    exact hy (hp.dvd_of_dvd_pow ((hp.dvd_or_dvd hv).resolve_left h23))
  · have hv : p ∣ y*(3*x-5*y) := by
      rw [show y*(3*x-5*y) = 2*(x^2+2*x*y-y^2)-p by
        simp only [B] at h; linear_combination -h]
      exact dvd_sub (dvd_mul_of_dvd_right he _) (dvd_refl _)
    have hz : p ∣ 3*x-5*y := (hp.dvd_or_dvd hv).resolve_left hy
    have hw : p ∣ 2^2*(23*y^2) := by
      rw [show 2^2*(23*y^2) = 9*p - (3*x-5*y)*(6*x+13*y) by
        simp only [B] at h; linear_combination 9*h]
      exact dvd_sub (dvd_mul_left _ _) (dvd_mul_of_dvd_left hz _)
    have hu := (hp.dvd_or_dvd hw).resolve_left (fun hh => h2 (hp.dvd_of_dvd_pow hh))
    exact hy (hp.dvd_of_dvd_pow ((hp.dvd_or_dvd hu).resolve_left h23))

theorem principal_balance {p x y : ℤ} (hp : Prime p) (h2 : ¬p ∣ 2) (h23 : ¬p ∣ 23)
    (h : A (x,y) = p) : Principal p := by
  obtain ⟨hy,hx⟩ := sepA hp h23 h
  have he : ¬p ∣ y*(2*x+y) := fun hg => (hp.dvd_or_dvd hg).elim hy hx
  intro n
  constructor
  · refine transfer (Or.inl rfl) finA finA hp h23 (x,y) (-6*y,x+y)
      (x+y,-y) (6*y,x) ?_ ?_ ?_ ?_ ?_ n
    · rw [← h]; simp only [cross,A]; ring
    · rw [← h]; simp only [cross,A]; ring
    · rwa [show cross (x,y) (x+y,-y) = -(y*(2*x+y)) by simp only [cross];ring,dvd_neg]
    · intro v; rw [← h]; simp only [cols,A]; ring
    · intro v; rw [← h]; simp only [cols,A]; ring
  · refine transfer (Or.inr rfl) finB finB hp h23 (x,2*y) (-3*y,x+y)
      (x+y,-2*y) (3*y,x) ?_ ?_ ?_ ?_ ?_ n
    · rw [← h]; simp only [cross,A]; ring
    · rw [← h]; simp only [cross,A]; ring
    · rw [show cross (x,2*y) (x+y,-2*y) = -(2*(y*(2*x+y))) by simp only [cross];ring,dvd_neg]
      exact fun hh => (hp.dvd_or_dvd hh).elim h2 he
    · intro v; rw [← h]; simp only [cols,A,B]; ring
    · intro v; rw [← h]; simp only [cols,A,B]; ring

def reflected (v : Grid) : Grid := (v.1,-v.2)
def reflectedB (v : Grid) := B (reflected v)

theorem reflected_image (n : ℤ) : shell reflectedB n = reflected '' shell B n := by
  ext v
  constructor
  · intro hv
    exact ⟨reflected v,hv,by simp [reflected]⟩
  · rintro ⟨w,hw,rfl⟩
    simpa [shell,reflectedB,reflected] using hw

theorem reflected_finite (n : ℤ) : (shell reflectedB n).Finite := by
  rw [reflected_image]
  exact (finB n).image _

theorem reflected_count (n : ℤ) : reps B n = reps reflectedB n := by
  have hi : Function.Injective reflected := by
    rintro ⟨x,y⟩ ⟨a,b⟩ hh
    simpa [reflected] using hh
  rw [reps,reps,reflected_image,Set.ncard_image_of_injective _ hi]

theorem other_balance {p x y : ℤ} (hp : Prime p) (h2 : ¬p ∣ 2) (h23 : ¬p ∣ 23)
    (h : B (x,y) = p) : Balance p := by
  obtain ⟨hy,hx,hxy⟩ := sepB hp h2 h23 h
  intro n
  constructor
  · conv_rhs => rhs; rw [reflected_count n]
    refine transfer (Or.inl rfl) finB reflected_finite hp h23 (2*x+y,-y) (3*y,x)
      (-2*x,-y) (x+3*y,-x) ?_ ?_ ?_ ?_ ?_ n
    · rw [← h]; simp only [cross,B]; ring
    · rw [← h]; simp only [cross,B]; ring
    · rw [show cross (2*x+y,-y) (-2*x,-y) = -(y*(4*x+y)) by simp only [cross];ring,dvd_neg]
      exact fun hh => (hp.dvd_or_dvd hh).elim hy hx
    · intro v; rw [← h]; simp only [cols,A,B]; ring
    · intro v; rw [← h]; simp only [cols,A,reflectedB,reflected,B]; ring
  · conv_rhs => rhs; rw [reflected_count n]
    refine transfer (Or.inr rfl) finA reflected_finite hp h23 (x,y) (-3*y,2*x+y)
      (-x+y,x+y) (-x-2*y,-x+y) ?_ ?_ ?_ ?_ ?_ n
    · rw [← h]; simp only [cross,B]; ring
    · rw [← h]; simp only [cross,B]; ring
    · rwa [show cross (x,y) (-x+y,x+y) = x^2+2*x*y-y^2 by simp only [cross];ring]
    · intro v; rw [← h]; simp only [cols,A,B]; ring
    · intro v; rw [← h]; simp only [cols,reflectedB,reflected,B]; ring

#print axioms primitive
#print axioms sepA
#print axioms sepB
#print axioms principal_balance
#print axioms other_balance
end FieldTarget.CylinderThesis.Ellipse
