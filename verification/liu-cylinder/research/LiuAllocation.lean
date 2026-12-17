/-! Exact enumeration of the two necessary integer inequalities printed
on pp. 131–132 of Liu, Theorem 32.2. Analytic enclosures are input data. -/
namespace LiuAllocation
set_option maxRecDepth 8192
set_option maxHeartbeats 5000000

abbrev Row := Int × Int × Int
abbrev State := List Int × Int × Int

def rows : List Row := [
  (1,293945892079,243978504048),
  (2,241901019923,194914180527),
  (1,225728712195,179978065053),
  (2,166970864157,127158936659),
  (2,12617690892,6486322856),
  (1,9034087878,4413907500),
  (1,3666813980,1561842318),
  (2,2955138674,1218051922),
  (2,2835116588,1161231136)]

def digits (e : Int) : List Int := if e = 1 then [-1,1] else [-2,0,2]

def advance (r : Row) (v : State) (k : Int) : State :=
  (v.1 ++ [k], v.2.1 + k*r.2.1, v.2.2 + k*r.2.2)

def budget (tail : List Row) : Int × Int :=
  tail.foldr (fun r s => (s.1 + r.1*r.2.1, s.2 + r.1*r.2.2)) (1045500000,724000000)

def keep (a b : Bool) (t : Int × Int) (v : State) : Bool :=
  (!a || ((v.2.1 + 73682759121).natAbs ≤ t.1.toNat)) &&
  (!b || ((v.2.2 + 66885155279).natAbs ≤ t.2.toNat))

def stages (a b : Bool) : List Row → List State → List Nat × List State
  | [], vs => ([], vs)
  | r::rs, vs =>
    let t := budget rs
    let ws := (vs.flatMap fun v => (digits r.1).map (advance r v)).filter (keep a b t)
    let next := stages a b rs ws
    (ws.length :: next.1, next.2)

def scan (a b : Bool) := stages a b rows [([],0,0)]

theorem two_rows : (scan true true).1 = [2,4,5,2,4,4,6,11,3] ∧
    (scan true true).2.map Prod.fst =
    [[-1,0,1,0,0,-1,1,-2,2],[-1,0,1,0,0,-1,1,0,0],[-1,0,1,0,0,-1,1,2,-2]] := by
  decide +kernel

theorem individual : (scan true false).2.length = 9 ∧ (scan false true).2.length = 9 := by
  decide +kernel

/-- Direct exhaustive check without the intermediate pruning. -/
def full : List Row → List State → List State
  | [], vs => vs
  | r::rs, vs => full rs (vs.flatMap fun v => (digits r.1).map (advance r v))

def allVectors := full rows [([],0,0)]
theorem population : allVectors.length = 3888 := by decide +kernel

end LiuAllocation
#print axioms LiuAllocation.two_rows
#print axioms LiuAllocation.individual
#print axioms LiuAllocation.population
