import Words
/- The repeated exponent-one slot is DeltaWords.lhs c z 1 after pow_one.
   Keep the same reversible pack and hexagonal clock as Words.lean. -/
noncomputable section
open scoped Quaternion ComplexConjugate
open MovingFamily
open DeltaWords (packPaint)
namespace DeltaSigns
set_option maxHeartbeats 3800000

def slot (c z : ℂ) := packPaint (c*z) (c*conj z)
def tr (z : ℂ) := 2*z.re
def det (z : ℂ) := z.re^2 + z.im^2
def phase : ℂ := (1 - (Real.sqrt 3 : ℂ)*Complex.I)/2

def H (c z : ℂ) :=
  let A := slot c z
  let F := slot c (conj z)
  (A*A*A).re + (F*F*F).re

def M (c z : ℂ) :=
  let A := slot c z
  let F := slot c (conj z)
  (F*F*A).re + (A*A*F).re

def contrast (c z : ℂ) :=
  let A := slot c z
  let F := slot c (conj z)
  (A*F*A*F).re - (A*A*F*F).re

theorem alternating (c z : ℂ) :
    contrast c z = -(det c)^2 * tr z^2 * (4*det z-tr z^2) := by
  simp [contrast,slot,packPaint,det,tr]
  ring

theorem swap (c z : ℂ) : H c (conj z) = H c z ∧ M c (conj z) = M c z ∧
    contrast c (conj z) = contrast c z := by
  rw [alternating,alternating]
  simp [H,M,det,tr,add_comm]

theorem pureWord (z : ℂ) : H phase z = tr z*(3*det z-2*tr z^2)/2 := by
  have aux (c : ℂ) : H c z =
      2*c.re*z.re*(4*(c.re^2*z.re^2+3*c.im^2*z.im^2)-6*det c*det z) := by
    simp [H,slot,packPaint,det]
    ring
  rw [aux]
  norm_num [det,tr,phase,div_pow,Real.sq_sqrt]
  ring

theorem mixedWord (z : ℂ) : M phase z = -tr z*(det z+tr z^2)/2 := by
  have aux (c : ℂ) : M c z =
      2*c.re*z.re*(4*(c.re^2*z.im^2-c.im^2*z.re^2)-2*det c*det z) := by
    simp [M,slot,packPaint,det]
    ring
  rw [aux]
  norm_num [det,tr,phase,div_pow,Real.sq_sqrt]
  ring

theorem recover (z : ℂ) (hd : 0 < det z) :
    2*(H phase z - 2*M phase z)/(5*det z) = tr z := by
  rw [pureWord,mixedWord]
  apply (div_eq_iff (by positivity : 5*det z ≠ 0)).mpr
  ring

/- In the spirit of Plane23.remembers, take the normal along with the
   factors. Here the ordered pair itself furnishes the normal. -/
local notation "Q" => ℍ[ℝ]
def normal (A F : Q) := A*F-F*A
def readNormal (A F : Q) := (A*F*normal A F).re

theorem flip (A F : Q) : normal F A = -normal A F := by
  simp [normal]

theorem fixedNormal (A F : Q) :
    (A*F).re = (F*A).re ∧
    readNormal A F = (A*F*A*F).re - (A*A*F*F).re ∧
    (F*A*normal A F).re = -readNormal A F := by
  refine ⟨?_,?_,?_⟩ <;> simp [readNormal,normal] <;> ring

theorem exchange (A F : Q) : readNormal F A = readNormal A F := by
  unfold readNormal
  rw [flip,mul_neg,Quaternion.re_neg,(fixedNormal A F).2.2,neg_neg]
  rfl

theorem transport (A F : Q) :
    normal (R A) (R F) = R (normal A F) ∧
    normal (C A) (C F) = C (normal A F) := by
  constructor <;> apply Quaternion.ext <;> simp [normal,R,C] <;> ring

theorem readTransport (A F : Q) :
    readNormal (R A) (R F) = readNormal A F ∧
    readNormal (C A) (C F) = readNormal A F := by
  unfold readNormal
  rw [(transport A F).1,(transport A F).2]
  exact ordered_invariant A F (normal A F)

theorem readSlot (c z : ℂ) :
    readNormal (slot c z) (slot c (conj z)) = contrast c z :=
  (fixedNormal _ _).2.1

theorem hexRead (z : ℂ) :
    readNormal (slot phase z) (slot phase (conj z)) =
      -tr z^2 * (4*det z-tr z^2) := by
  have unit : det phase = 1 := by
    norm_num [det,phase,div_pow,Real.sq_sqrt]
  rw [readSlot,alternating,unit]
  ring

theorem divisors : (2:ZMod 23)*12=1 ∧ (3:ZMod 23)*8=1 ∧ (5:ZMod 23)*14=1 := by decide
def turn23 (t d : ZMod 23) := -t^2*(4*d-t^2)
def mixed23 (t d : ZMod 23) := -t*(d+t^2)*12

theorem residues (t d : ZMod 23)
    (h : (t = -1 ∧ d = 1) ∨ (t = 0 ∧ d = -1) ∨ (t = 2 ∧ d = 1)) :
    (turn23 t d,mixed23 t d) =
      if t = -1 then (-3,1) else if t = 0 then (0,0) else (0,-5) := by
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> decide

theorem masks (t d : ZMod 23)
    (h : (t = -1 ∧ d = 1) ∨ (t = 0 ∧ d = -1) ∨ (t = 2 ∧ d = 1)) :
    -turn23 t d*8 = (if t = -1 then 1 else 0) ∧
    (-turn23 t d*8 - mixed23 t d)*14 = (if t = 2 then 1 else 0) := by
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> decide

#print axioms flip
#print axioms fixedNormal
#print axioms exchange
#print axioms transport
#print axioms readTransport
#print axioms readSlot
#print axioms hexRead
#print axioms divisors
#print axioms residues
#print axioms masks
#print axioms alternating
#print axioms swap
#print axioms pureWord
#print axioms mixedWord
#print axioms recover
end DeltaSigns

/- The same two orbit sums resolve the degree two and degree four traces.
   The phase is restarted after taking powers of the unpainted root. -/
namespace DeltaSigns

theorem normMul (z w : ℂ) : det (z*w) = det z * det w := by
  simp [det]; ring

theorem normPower (z : ℂ) (m : ℕ) : det (z^m) = det z ^ m := by
  induction m with
  | zero => simp [det]
  | succ m ih => rw [pow_succ,normMul,ih,pow_succ]

theorem cubicTrace (z : ℂ) : tr (z^3) = tr z ^ 3 - 3 * det z * tr z := by
  simp [tr, det, pow_succ]; ring

theorem powerWords (z : ℂ) (m : ℕ) :
    2 * H phase (z^m) - 4 * M phase (z^m) = 5 * det z ^ m * tr (z^m) ∧
    6 * M phase (z^m) - 8 * H phase (z^m) = 5 * tr (z^(m*3)) ∧
    contrast phase (z^m) + 2 * det z ^ (m*2) = tr (z^(m*4)) := by
  have unit : det phase = 1 := by norm_num [det,phase,div_pow,Real.sq_sqrt]
  rw [pureWord,mixedWord,alternating,unit,pow_mul z m 3,cubicTrace,pow_mul z m 4,
      pow_mul (det z) m 2,← normPower]
  refine ⟨by ring, by ring, ?_⟩
  generalize z^m = w
  simp [tr,det,pow_succ]; ring

/-- The four eigenvalues are w^3,w,w-bar,w-bar^3 at this unitary address. -/
def symCube (w : ℂ) := tr (w^3) + tr w

theorem channels (z : ℂ) (hu : det z = 1) (m : ℕ) :
    -2 * H phase (z^m) = tr (z^m) + 2 * symCube (z^m) ∧
    -2 * M phase (z^m) = 3 * tr (z^m) + symCube (z^m) ∧
    2 * M phase (z^m) - 6 * H phase (z^m) = 5 * symCube (z^m) ∧
    contrast phase (z^m) + 2 = tr (z^(m*4)) := by
  obtain ⟨a,b,c⟩ := powerWords z m
  rw [hu,one_pow] at a
  rw [hu,one_pow,mul_one] at c
  rw [pow_mul] at b
  unfold symCube
  refine ⟨?_,?_,?_,c⟩ <;> linarith only [a,b]

/-- Reduction of the integer amplitude polynomial in DeltaWords.start.
    Here 12 stands for the inverse of two. -/
def amplitude23 (t d : ZMod 23) := 3*12*d*(t^2-4*d)*(t^2-d)

theorem lossAndRecovery (t d : ZMod 23)
    (h : (t = -1 ∧ d = 1) ∨ (t = 0 ∧ d = -1) ∨ (t = 2 ∧ d = 1)) :
    t * amplitude23 t d = 0 ∧
    -amplitude23 t d * 4 = (if t = 0 then 1 else 0) ∧
    -turn23 t d * 8 - ((-turn23 t d * 8 - mixed23 t d)*14)*2 = -t ∧
    -turn23 t d * 8 * 3 - amplitude23 t d * 4 * 2 - 2 = -t := by
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> decide

#print axioms powerWords
#print axioms channels
#print axioms lossAndRecovery
end DeltaSigns
