import Mathlib.NumberTheory.LegendreSymbol.QuadraticChar.Basic
import Mathlib.Tactic.NormNum.Prime
import Mathlib.NumberTheory.LegendreSymbol.ZModChar
import Mathlib.NumberTheory.LSeries.DirichletContinuation
import Mathlib.NumberTheory.LucasPrimality

/-! Both quartic models use the same Dirichlet characters and scalar total. -/
namespace SuperZeta.HiddenQuarticQuaternion
noncomputable section
abbrev disc : ℕ := 41 * 457 * 1414835497
local instance : Fact (Nat.Prime 41) := ⟨by norm_num⟩
local instance : Fact (Nat.Prime 457) := ⟨by norm_num⟩
local instance : Fact (Nat.Prime 1414835497) := ⟨by
  apply lucas_primality 1414835497 10
  · decide +kernel
  · intro q hq hd
    rw [show (1414835497 : ℕ) - 1 = 2^3 * 3^2 * 4093 * 4801 by decide] at hd
    simp only [hq.dvd_mul] at hd
    rcases hd with ((h₂ | h₃) | h4093) | h4801
    · obtain rfl := Nat.prime_eq_prime_of_dvd_pow hq Nat.prime_two h₂
      decide +kernel
    · obtain rfl := Nat.prime_eq_prime_of_dvd_pow hq Nat.prime_three h₃
      decide +kernel
    · obtain rfl := (Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 4093)).mp h4093
      decide +kernel
    · obtain rfl := (Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 4801)).mp h4801
      decide +kernel⟩

def atPrime (p : ℕ) [Fact (Nat.Prime p)] : DirichletCharacter ℂ p :=
  (quadraticChar (ZMod p)).ringHomComp (Int.castRingHom ℂ)

def A : DirichletCharacter ℂ 4 := ZMod.χ₄.ringHomComp (Int.castRingHom ℂ)
def B : DirichletCharacter ℂ disc :=
  DirichletCharacter.changeLevel (show 41 ∣ disc by decide) (atPrime 41) *
  DirichletCharacter.changeLevel (show 457 ∣ disc by decide) (atPrime 457) *
  DirichletCharacter.changeLevel (show 1414835497 ∣ disc by decide) (atPrime 1414835497)
def AB : DirichletCharacter ℂ (4 * disc) :=
  DirichletCharacter.changeLevel (show 4 ∣ 4 * disc by decide) A *
  DirichletCharacter.changeLevel (show disc ∣ 4 * disc by decide) B

def total (w : ℂ) := (riemannZeta w * AB.LFunction w + A.LFunction w * B.LFunction w) / 2
end
end SuperZeta.HiddenQuarticQuaternion
