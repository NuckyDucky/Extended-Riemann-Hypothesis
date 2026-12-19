import EllipseCycle
import PrimeHornCoordinates
import PaintCubic

/-!
Use the actual cylinder trace on the lattice difference. Multiplication of
the level rotates the three slots, even at a vanishing first coordinate.
The ordered triangle is the same orbit in an oppositely oriented frame.
-/
noncomputable section
namespace FieldTarget.CylinderThesis.Ellipse
open PrimeHorn FieldTarget.Spire FieldTarget.Spire.Triangle
open Triad (ss s xi omega omega_coords)

def d (n : ℤ) : ℝ := (diff n:ℝ)
def axial (q n : ℤ) := scalarPhase (d n) (d (q*n)) (d (q^2*n))
def clockwise : ℂ := ⟨-1/2,-s/2⟩

theorem real_three {q : ℤ} (hq : q ≠ 0) (h : Balance q) (n : ℤ) :
    d n + d (q*n) + d (q^2*n) = 0 := by
  unfold d
  exact_mod_cast three_sum hq h n

theorem reverse_turn : clockwise * omega = 1 := by
  rw [omega_coords]
  apply Complex.ext <;> simp [clockwise]
  · linarith only [ss]
  · ring

theorem step_trace {q : ℤ} (hq : q ≠ 0) (h : Balance q) (n : ℤ) :
    axial q (q*n) = clockwise * axial q n := by
  have hc := real_three hq h n
  have hrot := scalar_phase_cycle (a := d (q*n)) (b := d (q^2*n)) (c := d n)
    (by linarith only [hc])
  have hret : d (q^3*n) = d n := by simp [d,returns hq h n]
  have hh : axial q n = omega * axial q (q*n) := by
    rw [axial,axial,←mul_assoc q q,←pow_two,←mul_assoc,←pow_succ,hret,omega_coords]
    simpa only [s,neg_div] using hrot
  rw [hh,←mul_assoc,reverse_turn,one_mul]

theorem iterate_trace {q : ℤ} (hq : q ≠ 0) (h : Balance q) (n : ℤ) (k : ℕ) :
    axial q (q^k*n) = clockwise^k * axial q n := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ',mul_assoc,step_trace hq h,ih,←mul_assoc,←pow_succ']

theorem step_norm {q : ℤ} (hq : q ≠ 0) (h : Balance q) (n : ℤ) :
    ‖axial q (q*n)‖ = ‖axial q n‖ := by
  have hn : Complex.normSq clockwise = 1 := by
    rw [Complex.normSq_apply]
    simp only [clockwise]
    linarith only [ss]
  rw [step_trace hq h,norm_mul,Complex.norm_def,hn,Real.sqrt_one,one_mul]

theorem initial {q n : ℤ} (hq : q ≠ 0) (h : Balance q) (hn : ¬q ∣ n) :
    axial q n = (⟨0,2*s/3*d n⟩ : ℂ) := by
  apply Complex.ext <;> simp [axial,scalarPhase,d,neutral hq h hn,negate_away hq h hn,s]
  ring

def strokeCoord (q n : ℤ) : ℝ × ℝ := (d n + d (q*n)/2, -s*d (q*n)/2)

theorem one_step {q : ℤ} (hq : q ≠ 0) (h : Balance q) (n : ℤ) :
    u (strokeCoord q (q*n)).1 (strokeCoord q (q*n)).2 =
    v (strokeCoord q n).1 (strokeCoord q n).2 := by
  have he : d (q^2*n) = -d n - d (q*n) := by linarith only [real_three hq h n]
  simp only [strokeCoord,←mul_assoc q q,←pow_two,he,v]
  apply Quaternion.ext <;> simp [u]
  · linear_combination (-d (q*n)/4)*ss
  · ring

def follow (q n : ℤ) := u (strokeCoord q n).1 (strokeCoord q n).2
def picture (q n : ℤ) := Orders.three 4 (follow q n) (follow q (q*n)) (follow q (q^2*n))

theorem orbit {q n : ℤ} (hq : q ≠ 0) (h : Balance q) (hn : ¬q ∣ n) :
    picture q n =
      1 + Orders.term 4 2 (areaPart (d n/2) (s*d n/2)) +
          Orders.term 4 3 (cubic (d n/2) (s*d n/2)) := by
  have he : d (q*n) = -d n := by simp [d,negate_away hq h hn]
  have hf : d (q^2*n) = 0 := by simp [d,neutral hq h hn]
  have hg : d (q^3*n) = d n := by simp [d,returns hq h n]
  have h1 : strokeCoord q n = (d n/2,s*d n/2) := by
    rw [strokeCoord,he]
    apply Prod.ext <;> simp
    ring
  have h2 : follow q (q*n) = v (d n/2) (s*d n/2) := by
    rw [follow,one_step hq h,h1]
  have h3 : follow q (q^2*n) = w (d n/2) (s*d n/2) := by
    simp only [follow,strokeCoord,←mul_assoc q (q^2),←pow_succ',hf,hg,w]
    apply Quaternion.ext <;> simp [u]
    · linarith only [congrArg (fun a : ℝ => a*d n) ss]
    · ring
  rw [picture,h2,h3,follow,h1]
  exact read_three _ _ 4

theorem measure {q n : ℤ} (hq : q ≠ 0) (h : Balance q) (hn : ¬q ∣ n) :
    (picture q n 0 2).re = 3*(d n)^2/2 ∧ (picture q n 0 3).imJ = (d n)^3 := by
  have hr : (d n/2)^2+(s*d n/2)^2 = (d n)^2 := by
    linear_combination ((d n)^2/4)*ss
  rw [orbit hq h hn,third]
  simp [Orders.term,areaPart,hr,v,u]
  linear_combination ((d n)^3/4)*ss

def splitMass (q n : ℤ) := ((picture q n 0 3).imJ + 4/3 * (picture q n 0 2).re)/16

theorem selector {q n : ℤ} (hq : q ≠ 0) (h : Balance q) (hn : ¬q ∣ n)
    (hd : d n = 4 ∨ d n = 0 ∨ d n = -2) :
    splitMass q n = if d n = 4 then 6 else 0 := by
  obtain ⟨h1,h2⟩ := measure hq h hn
  rw [splitMass,h1,h2]
  rcases hd with he|he|he <;> norm_num [he]

#print axioms step_trace
#print axioms iterate_trace
#print axioms step_norm
#print axioms initial
#print axioms one_step
#print axioms orbit
#print axioms measure
#print axioms selector
end FieldTarget.CylinderThesis.Ellipse
