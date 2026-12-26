import TurnDepth
/-! Executable regression checks. These do not supply any proof terms.
The algebraic obligations are in TurnContent, TurnCriterion and TurnDepth. -/
namespace Plane23.Patch23
private def quad (x y : ℤ) := x^2-x*y+y^2
private def joint (x y m : ℤ) :=
  Nat.gcd (Int.gcd (quad x y) (quad (x+m) y))
    (Int.gcd (quad x (y+m)) (quad (x+m) (y+m)))

/-- The raw determinant has valuation three at 13. The first patch
retains two powers. At the next shift depth the third reappears. -/
theorem thirteen :
    X 13 = -1872 ∧ PF.per 13 = 39 ∧
    (13:ℤ)^3 ∣ D (X 13) (PF.per 13) ∧ ¬ (13:ℤ)^4 ∣ D (X 13) (PF.per 13) ∧
    ¬ Common 13 (X 13) (PF.per 13) (13^3) ∧
    Common (13^2) (X 13) (PF.per 13) (13^3) := by
  simp only [depth,form]
  decide +kernel

#print axioms thirteen

-- Walk the two recurrences together. Compare the determinant content to
-- a direct cubic root search. At each depth compare all four terms with
-- the smaller finite differences, including for p = 3.
def regression (limit : ℕ) : IO Unit := do
  let mut b := ((0,0,1) : ℕ × ℕ × ℕ)
  let mut a := ((3,0,2) : ℕ × ℕ × ℕ)
  let mut count := 0
  let mut selected := 0
  let mut extra := 0
  for p in [0:limit+1] do
    if p.Prime ∧ p ≠ 23 then
      let x := -23*(b.1:ℤ)^2-9
      let y : ℤ := a.1
      let missing := !(List.range p).any (fun t => t^3 % p == (t+1) % p)
      let want := if missing then p^2 else 1
      if joint x y p != want then throw <| IO.userError s!"wrong common divisor at {p}"
      if missing then
        selected := selected+1
        if quad x y % (p:ℤ)^3 == 0 then
          IO.println s!"Extra valuation at {p}"
          extra := extra+1
      for k in [1:6] do
        let m : ℤ := (p:ℤ)^k
        let g := Nat.gcd (Int.gcd (quad x y) (m^2))
          (Int.gcd (m*(2*x-y)) (m*(2*y-x)))
        if joint x y m != g then throw <| IO.userError s!"difference mismatch at {p}^{k}"
      count := count+1
    b := (b.2.1,b.2.2,b.1+b.2.1)
    a := (a.2.1,a.2.2,a.1+a.2.1)
  if limit == 10000 && (count != 1228 || selected != 408 || extra != 1) then
    throw <| IO.userError "Unexpected regression counts"
  IO.println s!"Through {limit}, {count} unramified primes, {selected} no-root, {extra} with extra divisibility, {5*count} depth tests"

#eval regression 10000
end Plane23.Patch23
