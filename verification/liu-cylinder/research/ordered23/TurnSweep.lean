import TurnBasket
/-! Regression for exact rational products. The independent counts are
computed from the two recurrences as in TurnCases. No proof uses this IO. -/
namespace Plane23.Patch23
private def atIndex (p : ℕ) (init : ℕ × ℕ × ℕ) : ℕ := Id.run do
  let mut a := init
  for _ in [0:p] do a := (a.2.1,a.2.2,a.1+a.2.1)
  return a.1

private def rowAt (p t : ℕ) : ℤ := Id.run do
  let x : ℤ := -23*(atIndex p (0,0,1):ℤ)^2 - 9 - (p:ℤ)*t
  let y : ℤ := atIndex p (3,0,2)
  return x^2-x*y+y^2

def sweep : IO Unit := do
  let primes : List ℕ := [13,29,31,41,47,71,73,127]
  let mut sets := 0
  let mut rows := 0
  let mut moved := 0
  let mut hits := 0
  for s in primes.sublists do
    if s.isEmpty || s.any (fun p => p ≤ 2*s.length) then continue
    sets := sets + 1
    let m := s.prod
    let mut q : ℚ := 1
    let mut a : ℤ := 1
    for p in s do
      let b := rowAt p 0
      let sq := (p:ℤ)^2
      if b ≤ 0 || b % sq != 0 then throw <| IO.userError "bad numerator"
      a := a * (b / sq)
      let mut ok := false
      for t in [1:2*s.length+2] do
        let d := rowAt p t
        if d ≤ b || d % sq != 0 then throw <| IO.userError "bad denominator"
        if Nat.gcd (d / sq).natAbs m == 1 then
          q := q * ((b:ℚ) / d)
          rows := rows + 1
          if t > 1 then moved := moved + 1
          ok := true
          break
      if !ok then throw <| IO.userError "ran out of shifts"
    if q.num ≤ 0 || a % q.num != 0 || Nat.gcd q.den m != 1 ||
        Nat.gcd (a / q.num).natAbs m != 1 then
      throw <| IO.userError "selected valuation changed"
    for p in s do
      if q.num % (p:ℤ) == 0 then hits := hits + 1
  if sets != 247 || rows != 967 || moved != 114 || hits != 178 then
    throw <| IO.userError s!"unexpected counters {sets} {rows} {moved} {hits}"
  IO.println s!"{sets} products, {rows} rows, {moved} shifted beyond one, {hits} surviving prime-product pairs"

#eval sweep
end Plane23.Patch23
