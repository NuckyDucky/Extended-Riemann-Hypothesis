import PerrinFrame
/-! No-root criterion for the collective jet multiplier, over the actual cubic.
Finite-field fixed-point conversion follows Discriminant23CubicRootTrace.lean:74–85.
Vieta identities from Mathlib.Algebra.CubicDiscriminant. -/
namespace PF
open Polynomial
variable {K : Type} [Field K] {x y z : K}

theorem distinctTriple [IsAlgClosed K] (h23 : (23:K) ≠ 0) :
    ∃ x y z : K, Triple x y z ∧ x ≠ y ∧ x ≠ z ∧ y ≠ z := by
  let f : Cubic K := ⟨1,0,-1,-1⟩
  have h : f.a ≠ 0 := by simp [f]
  obtain ⟨x,y,z,e⟩ := (Cubic.splits_iff_roots_eq_three (φ := RingHom.id K) h).mp
    (IsAlgClosed.splits _)
  have b := Cubic.b_eq_three_roots h e
  have c := Cubic.c_eq_three_roots h e
  have d := Cubic.d_eq_three_roots h e
  have disc := Cubic.discr_eq_prod_three_roots h e
  have hd : f.discr = -23 := by norm_num [f,Cubic.discr]
  rw [hd] at disc
  simp [f] at b c d disc
  have nz : (x-y)*(x-z)*(y-z) ≠ 0 := by
    intro he
    rw [he] at disc
    simp [h23] at disc
  simp only [ne_eq,mul_eq_zero,sub_eq_zero,not_or] at nz
  exact ⟨x,y,z,⟨by linear_combination b, by linear_combination -c,
    d.symm⟩,nz.1.1,nz.1.2,nz.2⟩

theorem rotate {n : ℕ} (h : Triple x y z)
    (a : x^n=y) (b : y^n=z) (c : z^n=x) : (mult n : K) = 0 := by
  rw [trace h,a,b,c]
  linear_combination h.pairs

theorem stationary {n : ℕ} (h : Triple x y z)
    (a : x^n=x) (b : y^n=y) (c : z^n=z) : (mult n : K) = 3 := by
  rw [trace h,a,b,c]
  linear_combination (x+y+z)*h.sum - 2*h.pairs

theorem swap {n : ℕ} (h : Triple x y z)
    (a : x^n=x) (b : y^n=z) (c : z^n=y) :
    (mult n : K) = (x-y)*(x-z) := by
  rw [trace h,a,b,c]
  linear_combination h.pairs

theorem reverseTriple (h : Triple x y z) : Triple x z y :=
  ⟨by linear_combination h.sum,by linear_combination h.pairs,by linear_combination h.prod⟩

theorem roll (h : Triple x y z) : Triple y z x :=
  ⟨by linear_combination h.sum,by linear_combination h.pairs,by linear_combination h.prod⟩

theorem cycle_test (h : Triple x y z) (xy : x ≠ y) (xz : x ≠ z) (yz : y ≠ z)
    (h3 : (3:K) ≠ 0) (n : ℕ) (f : K →+* K) (hf : ∀ t, f t = t^n) :
    (mult n : K) = 0 ↔ x^n ≠ x ∧ y^n ≠ y ∧ z^n ≠ z := by
  have moves (u : K) (hu : u^3=u+1) : u^n=x ∨ u^n=y ∨ u^n=z := by
    have e := congrArg f hu
    rw [map_pow,map_add,map_one,hf] at e
    have eq := h.factor (u^n)
    rw [e,add_sub_cancel_left,sub_self] at eq
    simpa only [mul_eq_zero,sub_eq_zero,or_assoc] using eq
  have inj (a b : K) (ne : a ≠ b) : a^n ≠ b^n := by
    rw [← hf,← hf]
    exact f.injective.ne ne
  have d := inj x y xy
  have e := inj x z xz
  have g := inj y z yz
  obtain ⟨hx,hy,hz⟩ := h.roots
  rcases moves x hx with a|a|a <;> rcases moves y hy with b|b|b <;>
    rcases moves z hz with c|c|c <;> try solve | exfalso; grind only
  · rw [stationary h a b c]; simp [a,h3]
  · rw [swap h a b c]; simp [sub_eq_zero,a,xy,xz]
  · rw [swap (roll (roll h)) c a b]; simp [sub_eq_zero,c,xz.symm,yz.symm]
  · rw [rotate h a b c]; simp [a,b,c,xy.symm,yz.symm,xz]
  · rw [rotate (reverseTriple h) a c b]; simp [a,b,c,xz.symm,xy,yz]
  · rw [swap (roll h) b c a]; simp [sub_eq_zero,b,yz,xy.symm]

#print axioms cycle_test
end PF
