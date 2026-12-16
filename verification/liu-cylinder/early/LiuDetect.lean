import LiuLocal

/-! Independent finite checks in integer arithmetic. For the passage from
these endpoint inequalities to cyclotomic traces see EarlyReview.md. -/
namespace LiuLocal
set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

def margin (v : Vec) : Bool :=
  let (l,u) := box v
  if model v then l == unit v && u == unit v
  else decide (5*u < 4*unit v ∨ 6*unit v < 5*l)

theorem first_gap : (five ++ eight ++ nine).all margin = true := by decide +kernel

def b (v : Vec) (j : Nat) : Int := get v j
def orientation (v : Vec) :=
  36*((b v 2-b v (v.length-2))-(b v 1-b v (v.length-1)))

theorem seven_signed : ((eight.filter bad ++ five.filter bad).map orientation) =
    [108,-108,144,-144,252,-252,0] := by
  rw [seven_patterns.1,seven_patterns.2]
  decide +kernel

/-- Coordinates I,J of the sum with signs 1,s,t in block order. -/
def reading (s t : Int) (v : Vec) : Int × Int :=
  let f := fun j => b v j + s*b v (j+1) + t*b v (j+2)
  (f 0 - f 6, f 3 - f 0)
def size (l : List Vec) (s t : Int) := (l.map (reading s t)).eraseDups.length
def sizes (l : List Vec) := (size l 1 1,size l (-1) 1,size l 1 (-1),size l (-1) (-1))

theorem list14 : nine.filter bad = [[0,1,2,0,1,0,2,1,1],
    [0,3,1,0,0,2,2,0,0],
    [0,0,3,1,0,0,1,3,0],
    [0,2,0,1,1,1,1,0,2],
    [0,0,0,2,2,0,0,1,3],
    [0,1,1,2,0,1,0,2,1],
    [1,0,1,0,3,0,1,0,2],
    [1,1,2,0,1,1,1,1,0],
    [1,2,1,0,0,2,1,1,0],
    [1,0,1,1,1,1,0,2,1],
    [1,0,1,1,2,0,0,1,2],
    [1,2,0,1,0,3,0,1,0],
    [2,0,2,0,1,1,0,2,0],
    [2,1,0,0,2,2,0,0,1]] := by decide +kernel

theorem only_middle : sizes (nine.filter bad) = (5,14,10,12) ∧
    (nine.filter bad).all (fun v => reading (-1) 1 v != (-1,1)) = true := by
  rw [list14]
  decide +kernel

theorem full : size nine (-1) 1 = 44 ∧
    (nine.filter (fun v => reading (-1) 1 v == (-1,1))).length = 13 := by decide +kernel

/-- Multiply each block by the original ordered axis marks i, -k, j. -/
def axes (v : Vec) : Int × Int × Int × Int :=
  let i := fun j => b v j - b v (j+6)
  let y := fun j => b v (j+3) - b v j
  let k := fun j => b v (j+3) - b v (j+6)
  (-i 0+k 1-y 2, y 1+k 2, -k 0-i 1, y 0-i 2)

theorem axis_size : (nine.map axes).eraseDups.length=131 ∧
    (nine.filter (fun v => axes v == (1,0,0,1))).length = 6 ∧
    (nine.map (fun v => (axes v, b v 0-b v 6, b v 3-b v 0))).eraseDups.length = 200 :=
  by decide +kernel
end LiuLocal
#print axioms LiuLocal.first_gap
#print axioms LiuLocal.seven_signed
#print axioms LiuLocal.list14
#print axioms LiuLocal.only_middle
#print axioms LiuLocal.full
#print axioms LiuLocal.axis_size
