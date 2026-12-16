/-! Local integer spectra of Liu §23 (attached pp. 71–75).
Input conditions on the vectors are dimension, determinant and the
multiplicities after the indicated power. The tests below use integer
lower and upper endpoints for real cyclotomic expressions. -/
namespace LiuLocal
set_option maxRecDepth 30000
set_option maxHeartbeats 20000000
abbrev Vec := List Nat

def compositions : Nat → Nat → List Vec
  | 0, n => if n=0 then [[]] else []
  | 1, n => [[n]]
  | k+2, n => (List.range (n+1)).flatMap fun i =>
      (compositions (k+1) (n-i)).map (i :: ·)

def detOK (v : Vec) (r : Nat) := decide
  (((v.zipIdx.map fun (b,j) => b*j).sum % v.length) = r)

def five := (compositions 5 9).filter (fun v => detOK v 0)
def eight := ((List.range 2).flatMap fun a =>
    (List.range 3).flatMap fun b =>
    (List.range 3).flatMap fun c =>
    (List.range 3).map fun d => [a,b,c,d,1-a,2-b,2-c,2-d]).filter (fun v => detOK v 4)
def nine := ((compositions 3 2).flatMap fun a =>
    (compositions 3 3).flatMap fun b =>
    (compositions 3 3).map fun c =>
      [a[0]!,b[0]!,c[0]!,a[1]!,b[1]!,c[1]!,a[2]!,b[2]!,c[2]!]).filter (fun v => detOK v 0)

def get (v : Vec) (k : Nat) := v[k % v.length]?.getD 0
def corr (v : Vec) (j : Nat) : Int :=
  ((v.zipIdx.map fun (b,k) => b * get v (j+k)).sum : Nat)
def symmetric (v : Vec) : Vec := (List.range v.length).map fun j =>
  ((v.zipIdx.map fun (b,k) => b * get v (v.length+j-k) +
    if 2*k % v.length = j then b else 0).sum)/2

def scale : Int := 1000000
def band (a b c l : Int) : Int × Int :=
  let y := a*scale*scale
  let z := b*scale
  (y + min (z*l) (z*(l+1)) + min (c*l*l) (c*(l+1)*(l+1)),
   y + max (z*l) (z*(l+1)) + max (c*l*l) (c*(l+1)*(l+1)))

/-- Enclose twice the squared trace times 10^12 for m=5, and the
squared trace times 10^12 for m=8,9. -/
def box (v : Vec) : Int × Int :=
  let s := corr v
  let a := s 0
  let b := s 1
  let c := s 2
  if v.length=5 then band (2*a-b-c) (b-c) 0 2236067
  else if v.length=8 then band (a-s 4) (b-s 3) 0 1414213
  else
    let d := s 4
    band (a-s 3-2*(c-d)) (b-d) (c-d) 1532088

def unit (v : Vec) : Int := if v.length=5 then 2000000000000 else 1000000000000
def bad (v : Vec) := decide ((box v).2 < unit v)
def accounted (v : Vec) := bad v || decide (unit v ≤ (box v).1)
def model (v : Vec) : Bool :=
  let q := (v.sum+1)/v.length
  v == (q-1)::List.replicate (v.length-1) q
def checked (v : Vec) : Bool :=
  let b := box (symmetric v)
  if model v then b == (0,0) else decide (unit v < 25*b.1)

theorem candidates : five.length = 143 ∧ eight.length = 27 ∧ nine.length = 200 := by
  decide +kernel
theorem seven_patterns : eight.filter bad = [[0,1,2,0,1,1,0,2],[0,2,0,1,1,0,2,1]] ∧
    five.filter bad = [[1,2,3,0,3],[1,3,0,3,2],[2,0,4,0,3],[2,3,0,4,0],[3,1,2,2,1]] := by
  decide +kernel
theorem fourteen : (nine.filter bad).length = 14 := by decide +kernel
theorem fully_classified : (five ++ eight ++ nine).all accounted = true := by decide +kernel
theorem five_gap : five.all checked = true := by decide +kernel
theorem eight_gap : eight.all checked = true := by decide +kernel
theorem nine_gap : nine.all checked = true := by decide +kernel
theorem exact_models : (five ++ eight ++ nine).filter model =
    [[1,2,2,2,2],[0,1,1,1,1,1,1,1],[0,1,1,1,1,1,1,1,1]] := by decide +kernel
end LiuLocal
#print axioms LiuLocal.candidates
#print axioms LiuLocal.seven_patterns
#print axioms LiuLocal.fourteen
#print axioms LiuLocal.fully_classified
#print axioms LiuLocal.five_gap
#print axioms LiuLocal.eight_gap
#print axioms LiuLocal.nine_gap
#print axioms LiuLocal.exact_models
