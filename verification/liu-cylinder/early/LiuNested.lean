import LiuTriplet
import LiuDetect
import CylinderTripletFrames
import Mathlib.Algebra.DualNumber

/-! Apply a fresh square-zero tag to one whole block in the original
i, -k, j frame. The injectivity theorem works on the entire paint plane. -/
noncomputable section
namespace PrimeHorn.InnerPaint.Triplet
open DualNumber
abbrev Q := Quaternion ℤ
def iAxis : Q := ⟨0,1,0,0⟩
def nkAxis : Q := ⟨0,0,0,-1⟩
def jAxis : Q := ⟨0,0,1,0⟩

def rat (x : Q) : Quaternion ℚ := ⟨x.re,x.imI,x.imJ,x.imK⟩
theorem original_frame :
    rat iAxis = CylinderTripletFrames.axisMark 0 ∧
    rat nkAxis = CylinderTripletFrames.axisMark 1 ∧
    rat jAxis = CylinderTripletFrames.axisMark 2 := by
  norm_num [rat,iAxis,nkAxis,jAxis,CylinderTripletFrames.axisMark]

def plain (p q r : Q) := iAxis*p + nkAxis*q + jAxis*r
def put (p : Q) : DualNumber Q := ⟨p,0⟩
def fresh (p q r : Q) : DualNumber Q :=
  put iAxis * ((1+ε)*put p) + put nkAxis * put q + put jAxis * put r

theorem fresh_eq (p q r : Q) : fresh p q r = ⟨plain p q r, iAxis*p⟩ := by
  apply TrivSqZeroExt.ext
  · change iAxis*((1+0)*p)+nkAxis*q+jAxis*r = iAxis*p+nkAxis*q+jAxis*r
    simp
  · change iAxis*((1+0)*0+(0+1)*p)+0*((1+0)*p)+(nkAxis*0+0*q)+(jAxis*0+0*r) = iAxis*p
    simp

def flat (q : Q) := q.re=0 ∧ q.imK=q.imI+q.imJ

theorem in_plane (a b c : ℤ) : flat (paint a b c) := by
  rw [coordinates]
  exact ⟨rfl,show b-c=a-c+(b-a) by ring⟩

/-- Left multiplication by the other two axes carries the same plane
to two complementary planes. No positivity, size or determinant is used. -/
theorem separate (q r u v : Q) (hq : flat q) (hr : flat r) (hu : flat u) (hv : flat v)
    (e : nkAxis*q+jAxis*r=nkAxis*u+jAxis*v) : q=u ∧ r=v := by
  have a := congrArg (fun z : Q => z.re) e
  have b := congrArg (fun z : Q => z.imI) e
  have c := congrArg (fun z : Q => z.imJ) e
  have d := congrArg (fun z : Q => z.imK) e
  simp [nkAxis,jAxis] at a b c d
  unfold flat at hq hr hu hv
  constructor <;> apply Quaternion.ext <;> omega

theorem fresh_injective (p q r t u v : Q) (hq : flat q) (hr : flat r)
    (hu : flat u) (hv : flat v) :
    fresh p q r = fresh t u v ↔ p=t ∧ q=u ∧ r=v := by
  constructor
  · intro e
    rw [fresh_eq,fresh_eq] at e
    have x : iAxis*p=iAxis*t := congrArg TrivSqZeroExt.snd e
    have y : plain p q r=plain t u v := congrArg TrivSqZeroExt.fst e
    have hp : p=t := by
      have z := congrArg (fun s => -iAxis*s) x
      simp only [← mul_assoc,show -iAxis*iAxis=1 by rfl,one_mul] at z
      exact z
    unfold plain at y
    rw [add_assoc,add_assoc (iAxis*t),x] at y
    exact ⟨hp,separate q r u v hq hr hu hv (add_left_cancel y)⟩
  · rintro ⟨rfl,rfl,rfl⟩
    rfl

theorem same_with_total (a b c d e f : ℤ) (hs : a+b+c=d+e+f) :
    paint a b c = paint d e f ↔ a=d ∧ b=e ∧ c=f := by
  rw [same_iff]
  omega

theorem spectra (a b c d e f g h i A B C D E F G H I : ℤ)
    (h0 : a+d+g=A+D+G) (h1 : b+e+h=B+E+H) (h2 : c+f+i=C+F+I) :
    fresh (paint a d g) (paint b e h) (paint c f i) =
      fresh (paint A D G) (paint B E H) (paint C F I) ↔
    (a=A ∧ d=D ∧ g=G) ∧ (b=B ∧ e=E ∧ h=H) ∧ (c=C ∧ f=F ∧ i=I) := by
  rw [fresh_injective _ _ _ _ _ _ (in_plane ..) (in_plane ..) (in_plane ..) (in_plane ..),
      same_with_total _ _ _ _ _ _ h0,same_with_total _ _ _ _ _ _ h1,
      same_with_total _ _ _ _ _ _ h2]

theorem counterexample :
    paint 0 1 1 = -marks 0 ∧ paint 2 0 0 = 2*marks 0 ∧
    paint 1 1 1 = 0 ∧ paint 3 0 0 = 3*marks 0 ∧
    (1+2*1+3*0+4*1+5*1+6*0+7*1+8*1:ℤ)%9=0 := by
  exact ⟨rfl,rfl,rfl,rfl,rfl⟩

open LiuLocal
def block (v : Vec) (r : Nat) := paint (b v r) (b v (r+3)) (b v (r+6))
def coords (x : Q) := (x.re,x.imI,x.imJ,x.imK)
theorem axis_code (v : Vec) :
    coords (plain (block v 0) (block v 1) (block v 2)) = axes v := by
  simp [coords,block,plain,coordinates,iAxis,nkAxis,jAxis,axes]
  omega

theorem sign_code (v : Vec) :
    let p := block v 0 - block v 1 + block v 2
    (p.imI,p.imJ) = reading (-1) 1 v := by
  simp [block,coordinates,reading]
  omega

end PrimeHorn.InnerPaint.Triplet
end
open PrimeHorn.InnerPaint.Triplet
#print axioms original_frame
#print axioms fresh_eq
#print axioms separate
#print axioms fresh_injective
#print axioms spectra
#print axioms counterexample
#print axioms axis_code
#print axioms sign_code
