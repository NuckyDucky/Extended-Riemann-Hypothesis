import SzpiroFieldMonotone

set_option autoImplicit false
set_option maxHeartbeats 2000000

namespace FormalTargetFourthPass

private theorem factorialPowerBound (n x : ℕ) (h : n ≤ x) : n.factorial ≤ x ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.factorial_succ, pow_succ]
    calc
      (n + 1) * n.factorial ≤ x * x ^ n := Nat.mul_le_mul h (ih (by omega))
      _ = x ^ n * x := Nat.mul_comm _ _

private theorem linearPowerBound (x : ℕ) (hx : 12 ≤ x) :
    160*x+2 ≤ (2:ℕ)^x := by
  induction x with
  | zero => omega
  | succ x ih =>
    by_cases h : 12 ≤ x
    · have h' := ih h
      rw [pow_succ]
      omega
    · have hx' : x = 11 := by omega
      subst x
      decide

private theorem twoPowerMono {a b : ℕ} (h : a ≤ b) :
    (2:ℕ)^a ≤ 2^b :=
  Nat.pow_le_pow_of_le (by decide : 1 < (2:ℕ)) h

private theorem selfLeTwoPower (x : ℕ) : x ≤ (2:ℕ)^x := by
  induction x with
  | zero => simp
  | succ x ih =>
    rw [pow_succ]
    have hpos : 0 < (2:ℕ)^x := by positivity
    omega

private theorem towerMono (x : ℕ) :
    Monotone (fun h => SzpiroConjecture.AbcStatement.tower h x) := by
  apply monotone_nat_of_le_succ
  intro h
  change SzpiroConjecture.AbcStatement.tower h x ≤
    2 ^ SzpiroConjecture.AbcStatement.tower h x
  exact selfLeTwoPower _

/-- Bound the exponent symbolically, without evaluating a tower. -/
private theorem exponentBound (d m : ℕ) :
    (d+3).factorial^160 * (36*m+42)^2 ≤
      SzpiroConjecture.AbcStatement.tower 3 (d+36*m+40) := by
  let x : ℕ := d+36*m+40
  let u : ℕ := 2^x
  have hx : 12 ≤ x := by dsimp [x]; omega
  have hlin : 160*x+2 ≤ u := linearPowerBound x hx
  have hxu : x ≤ u := by omega
  have h2x : 2*x ≤ u := by omega
  have hd : d+3 ≤ x := by dsimp [x]; omega
  have hm0 : 36*m+42 ≤ 160*x+2 := by dsimp [x]; omega
  have hm : 36*m+42 ≤ u := hm0.trans hlin
  have hu : 1 < u := by omega
  have hfac : (d+3).factorial ≤ u^x :=
    (factorialPowerBound (d+3) u (hd.trans hxu)).trans
      (Nat.pow_le_pow_of_le hu hd)
  have hA : (d+3).factorial^160 * (36*m+42)^2 ≤ u^(160*x+2) := by
    calc
      _ ≤ (u^x)^160 * u^2 :=
        Nat.mul_le_mul (Nat.pow_le_pow_left hfac 160) (Nat.pow_le_pow_left hm 2)
      _ = u^(x*160+2) := by
        calc
          (u^x)^160 * u^2 = u^(x*160) * u^2 :=
            congrArg (fun y : ℕ => y * u^2) (pow_mul u x 160).symm
          _ = u^(x*160+2) := (pow_add u (x*160) 2).symm
      _ = u^(160*x+2) := by rw [Nat.mul_comm x 160]
  have huu : u*u = 2^(2*x) := by
    calc
      u*u = u^2 := (pow_two u).symm
      _ = 2^(x*2) := (pow_mul (2:ℕ) x 2).symm
      _ = 2^(2*x) := by rw [Nat.mul_comm x 2]
  calc
    _ ≤ u^(160*x+2) := hA
    _ ≤ u^u := Nat.pow_le_pow_of_le hu hlin
    _ = 2^(x*u) := (pow_mul (2:ℕ) x u).symm
    _ ≤ 2^(u*u) := twoPowerMono (Nat.mul_le_mul_right u hxu)
    _ = 2^(2^(2*x)) := by rw [huu]
    _ ≤ 2^(2^u) := twoPowerMono (twoPowerMono h2x)
    _ = SzpiroConjecture.AbcStatement.tower 3 x := rfl

theorem sharpFieldConstantComparison (d m : ℕ) :
    7 * 2 ^ 2 ^ ((d + 3).factorial ^ 160 * (36 * m + 42) ^ 2) + 72 ≤
      SzpiroConjecture.Corollaries.szpiroFieldSharpConst
        SzpiroConjecture.Arithmetic.ExplicitConstantsForm.sharpConstant d m := by
  let x := d+36*m+40
  have he : (d+3).factorial^160 * (36*m+42)^2 ≤
      SzpiroConjecture.AbcStatement.tower 3 x := exponentBound d m
  have hp : (2:ℕ) ^ (2 ^ ((d+3).factorial^160 * (36*m+42)^2)) ≤
      SzpiroConjecture.AbcStatement.tower 5 x :=
    twoPowerMono (twoPowerMono he)
  have ht : SzpiroConjecture.AbcStatement.tower 5 x ≤
      SzpiroConjecture.AbcStatement.tower (100*(d+1)) x :=
    towerMono x (by omega)
  change 7 * 2 ^ 2 ^ ((d + 3).factorial ^ 160 * (36 * m + 42) ^ 2) + 72 ≤
    7 * SzpiroConjecture.AbcStatement.tower (100*(d+1)) x + 72
  exact Nat.add_le_add_right (Nat.mul_le_mul_left 7 (hp.trans ht)) 72

theorem sharpOverField_implies_original :
    SzpiroConjectureSharp.OverField → SzpiroConjecture.OverField :=
  szpiroFieldOfBound sharpFieldConstantComparison

#print axioms sharpFieldConstantComparison
#print axioms sharpOverField_implies_original
end FormalTargetFourthPass
