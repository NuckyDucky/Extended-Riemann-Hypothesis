import CylinderTripletFrames
/-! Certificate of the two signed Dottie generators, using twice each
quaternion to work over the integers. See DottieOriginal.original_turn.
No Galois realization or descent hypothesis is included. -/
namespace LiuBinary
open CylinderTripletFrames
set_option maxHeartbeats 6000000
abbrev Four := Int × Int × Int × Int
def pos : Four := (1,1,1,-1)
def neg : Four := (1,-1,-1,-1)
def half (x : Four) : Quaternion ℚ :=
  ⟨(x.1:ℚ)/2,(x.2.1:ℚ)/2,(x.2.2.1:ℚ)/2,(x.2.2.2:ℚ)/2⟩
theorem generators : half pos = turnRotor ∧
    half neg = (⟨0,-1,0,0⟩ : Quaternion ℚ)*turnRotor := by
  rw [turnRotor_eq]
  constructor <;> apply Quaternion.ext <;> norm_num [half,pos,neg]

def product (p q : Four) : Four :=
  let (a,b,c,d) := p
  let (w,x,y,z) := q
  (a*w-b*x-c*y-d*z,a*x+b*w+c*z-d*y,a*y-b*z+c*w+d*x,a*z+b*y-c*x+d*w)
def twice (p : Four) : Four := (2*p.1,2*p.2.1,2*p.2.2.1,2*p.2.2.2)
theorem exact_mul (p q r : Four) (h : product p q = twice r) :
    half p * half q = half r := by
  rcases p with ⟨a,b,c,d⟩
  rcases q with ⟨w,x,y,z⟩
  rcases r with ⟨i,j,k,l⟩
  simp only [product,twice,Prod.mk.injEq] at h
  obtain ⟨A,B,C,D⟩ := h
  have A' := congrArg (fun t : ℤ => (t : ℚ)) A
  have B' := congrArg (fun t : ℤ => (t : ℚ)) B
  have C' := congrArg (fun t : ℤ => (t : ℚ)) C
  have D' := congrArg (fun t : ℤ => (t : ℚ)) D
  push_cast at A' B' C' D'
  apply Quaternion.ext <;> simp [half] <;> linarith

def rows : List Four := [(2,0,0,0),
  (1,1,1,-1),
  (1,-1,-1,-1),
  (-1,1,1,-1),
  (1,1,-1,-1),
  (1,-1,1,-1),
  (-1,-1,-1,-1),
  (-2,0,0,0),
  (0,2,0,0),
  (0,0,0,-2),
  (0,0,-2,0),
  (0,0,2,0),
  (0,-2,0,0),
  (-1,-1,-1,1),
  (-1,1,1,1),
  (-1,1,-1,-1),
  (1,1,-1,1),
  (-1,-1,1,-1),
  (1,-1,1,1),
  (1,-1,-1,1),
  (-1,-1,1,1),
  (-1,1,-1,1),
  (1,1,1,1),
  (0,0,0,2)]
def parents : List (Nat × Bool) := [(0,false),
  (0,false),
  (0,true),
  (1,false),
  (1,true),
  (2,false),
  (2,true),
  (3,false),
  (3,true),
  (4,false),
  (4,true),
  (5,false),
  (6,false),
  (7,false),
  (7,true),
  (8,false),
  (8,true),
  (9,false),
  (12,false),
  (13,false),
  (13,true),
  (14,false),
  (14,true),
  (20,false)]
def reached (n : Nat) : Bool :=
  let p := parents[n]?.getD (0,false)
  let g := if p.2 then neg else pos
  decide (p.1 < n) && product g (rows[p.1]?.getD (0,0,0,0)) ==
    twice (rows[n]?.getD (0,0,0,0))
def step (p q : Four) := rows.any fun r => product p q == twice r

theorem orbit : rows.length = 24 ∧ rows.head? = some (2,0,0,0) ∧
    ((List.range rows.length).drop 1).all reached = true ∧
    rows.all (fun q => step pos q && step neg q) = true := by decide +kernel

/-- Row-major matrix of q/2 modulo five, with i=diag(2,-2). -/
def mat (p : Four) : Four :=
  let (a,b,c,d) := p
  ((3*(a+2*b))%5,(3*(c+2*d))%5,(3*(-c+2*d))%5,(3*(a-2*b))%5)
def times (p q : Four) : Four :=
  let (a,b,c,d) := p
  let (w,x,y,z) := q
  ((a*w+b*y)%5,(a*x+b*z)%5,(c*w+d*y)%5,(c*x+d*z)%5)
def fixedFree (p : Four) : Bool :=
  let (a,b,c,d) := p
  (a*d-b*c)%5 == 1 && (p == (1,0,0,1) || ((1-a)*(1-d)-b*c)%5 != 0)
def compatible (p q : Four) :=
  rows.any fun r => product p q == twice r && times (mat p) (mat q) == mat r
theorem faithful : (rows.map mat).eraseDups.length = 24 ∧
    (rows.map mat).all fixedFree = true ∧
    rows.all (fun q => compatible pos q && compatible neg q) = true := by decide +kernel

/-- Liu's order-three matrix in the basis (v, -r v) with v=(1,0). -/
theorem page57 : let C := mat (-1,-1,-1,1)
                 let P : Four := (1,1,0,4)
                 C = (1,3,4,3) ∧ times C P = times P (0,4,1,4) ∧
                 times C (times C C) = (1,0,0,1) := by decide +kernel
end LiuBinary
#print axioms LiuBinary.generators
#print axioms LiuBinary.exact_mul
#print axioms LiuBinary.orbit
#print axioms LiuBinary.faithful
#print axioms LiuBinary.page57
