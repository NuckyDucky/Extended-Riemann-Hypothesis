import PrimeOrbQuaternionArray29

/-!
# Scalar polarization of a signed sum of ordered swaps

Read the same scalar at b+g and b-g. The odd part is linear in g.
If both contractions agree at b, the one-sided expression is integral
with no denominator. Only the local cost of that side is charged.
-/
noncomputable section
namespace PrimeOrb.QuaternionScan
open FieldTarget FieldTarget.CylinderTest
open FieldTarget.CylinderThesis.Triad (s s_pos)
open OAI.NumberTheory.Transcendence.Tensor.Diagonal.Crossing
open Finset
set_option maxHeartbeats 1400000
set_option maxRecDepth 4800

variable {A I : Type} [Fintype A] [Fintype I]

def score (u v : A → I → ℤ) (g : I → ℤ) : ℝ := ∑ a, ray (u a) g (v a) g
def arm (u v : A → I → ℤ) (b : I → ℤ) (i : I) : ℤ :=
  ∑ a, u a i * pairing (v a) b
def localCost (u v : A → I → ℤ) (b : I → ℤ) (i : I) : ℤ :=
  ∑ a, |u a i * pairing (v a) b|

theorem arm_eq (u v : A → I → ℤ) (b g : I → ℤ) :
    pairing (arm u v b) g = ∑ a, pairing (u a) g * pairing (v a) b := by
  unfold pairing arm
  simp only [pairing,Finset.sum_mul]
  rw [Finset.sum_comm]
  exact sum_congr rfl fun a _ => sum_congr rfl fun i _ => by ac_rfl

theorem score_eq (u v : A → I → ℤ) (b : I → ℤ) :
    score u v b = 4*s*(pairing (arm u v b) b : ℝ) := by
  simp only [score,ray_eq,← Finset.mul_sum,← Int.cast_sum,arm_eq]

theorem polar (u v : A → I → ℤ) (b g : I → ℤ) :
    score u v (b+g) - score u v (b-g) =
      8*s*((pairing (arm u v b) g : ℝ) + (pairing (arm v u b) g : ℝ)) := by
  have plus (f : I → ℤ) : pairing f (b+g) = pairing f b + pairing f g := by
    simp only [pairing,Pi.add_apply,mul_add,sum_add_distrib]
  have minus (f : I → ℤ) : pairing f (b-g) = pairing f b - pairing f g := by
    simp only [pairing,Pi.sub_apply,mul_sub,sum_sub_distrib]
  rw [score,score,arm_eq,arm_eq,← Finset.sum_sub_distrib,Int.cast_sum,Int.cast_sum,
    ← Finset.sum_add_distrib,Finset.mul_sum]
  refine sum_congr rfl fun a _ => ?_
  simp only [ray_eq,plus,minus,Int.cast_mul,Int.cast_add,Int.cast_sub]
  ring

theorem centered (u v : A → I → ℤ) (b g : I → ℤ) (agree : arm u v b = arm v u b) :
    score u v (b+g) - score u v (b-g) = 16*s*(pairing (arm u v b) g : ℝ) := by
  rw [polar,← agree]
  ring

theorem level (u v : A → I → ℤ) (b g : I → ℤ) (agree : arm u v b = arm v u b) :
    score u v (b+g) = score u v (b-g) ↔ pairing (arm u v b) g = 0 := by
  rw [← sub_eq_zero,centered u v b g agree,mul_eq_zero]
  simp [(mul_pos (show (0:ℝ) < 16 by norm_num) s_pos).ne']

theorem survives (u v : A → I → ℤ) (b : I → ℤ) :
    score u v b ≠ 0 ↔ pairing (arm u v b) b ≠ 0 := by
  rw [score_eq,ne_eq,mul_eq_zero]
  simp [(mul_pos (show (0:ℝ) < 4 by norm_num) s_pos).ne']

variable {w r C : ℕ}

def PolarTest (C : ℕ) (t : Fin r → Term w) (u v : A → Quad w → ℤ) : Prop :=
  arm u v target = arm v u target ∧
  (∀ p, localCost u v target p ≤ 2^(C*w)) ∧
  (∀ j, score u v (target + read (t j)) = score u v (target - read (t j))) ∧
  score u v target ≠ 0

theorem polar_test (t : Fin r → Term w) (u v : A → Quad w → ℤ)
    (h : PolarTest C t u v) : Separates C t := by
  obtain ⟨a,c,e,z⟩ := h
  refine ⟨arm u v target, fun p => ?_, fun j => (level u v _ _ a).mp (e j),
    (survives u v _).mp z⟩
  exact (Finset.abs_sum_le_sum_abs ..).trans (c p)

/-- Without agreement use both integer contractions. The target reading
is doubled. The sum of the two local costs gives a sufficient bound. -/
theorem two_sided (t : Fin r → Term w) (u v : A → Quad w → ℤ)
    (h : ∀ p, localCost u v target p + localCost v u target p ≤ 2^(C*w))
    (cancel : ∀ j, score u v (target + read (t j)) = score u v (target - read (t j)))
    (z : score u v target ≠ 0) : Separates C t := by
  have plus (g : Quad w → ℤ) :
      pairing (arm u v target + arm v u target) g =
        pairing (arm u v target) g + pairing (arm v u target) g := by
    simp only [pairing,Pi.add_apply,add_mul,sum_add_distrib]
  refine ⟨arm u v target + arm v u target,fun p => ?_,fun j => ?_,?_⟩
  · rw [Pi.add_apply]
    refine (abs_add_le _ _).trans (le_trans ?_ (h p))
    exact add_le_add (Finset.abs_sum_le_sum_abs ..) (Finset.abs_sum_le_sum_abs ..)
  · have eq := polar u v target (read (t j))
    rw [cancel j,sub_self,← Int.cast_add,← plus] at eq
    have hh := (mul_eq_zero.mp eq.symm).resolve_left
      (mul_pos (show (0:ℝ) < 8 by norm_num) s_pos).ne'
    exact Int.cast_eq_zero.mp hh
  · have a := (survives u v target).mp z
    have b : pairing (arm v u target) target = pairing (arm u v target) target := by
      rw [arm_eq,arm_eq]
      exact sum_congr rfl fun _ _ => mul_comm _ _
    change pairing _ _ ≠ 0
    rw [plus,b]
    omega

/-- Rank two suffices. The second row of v may be large, but its
pairing with the target is zero and so it contributes zero local cost. -/
theorem polar_iff (C : ℕ) (t : Fin r → Term w) :
    Separates C t ↔ ∃ u v : Fin 2 → Quad w → ℤ, PolarTest C t u v := by
  constructor
  · rintro ⟨f,h,k,n⟩
    let x : Quad w := ((0,0),(0,0))
    let e := fun p : Quad w => if p = x then (1:ℤ) else 0
    have he : pairing e target = 1 := by
      calc
        pairing e target = target x := by simp [pairing,e,ite_mul]
        _ = 1 := by simp [x,target]
    let m := pairing f target
    let d := fun p => f p - m * e p
    have hd : pairing d target = 0 := by
      unfold pairing at he ⊢
      simp only [d,sub_mul,mul_assoc,sum_sub_distrib,← Finset.mul_sum,he,mul_one]
      exact sub_self _
    let u := fun a : Fin 2 => if a = 0 then f else e
    let v := fun a : Fin 2 => if a = 0 then e else d
    have a : arm u v target = f := by
      funext p
      simp [arm,Fin.sum_univ_two,u,v,he,hd]
    have b : arm v u target = f := by
      funext p
      simp [arm,Fin.sum_univ_two,u,v,he,d,m]
      ring
    have agree := a.trans b.symm
    refine ⟨u,v,agree,fun p => ?_,fun j => (level u v _ _ agree).mpr ?_,
      (survives u v _).mpr ?_⟩
    · simpa [localCost,Fin.sum_univ_two,u,v,he,hd] using h p
    · rw [a]
      exact k j
    · rw [a]
      exact n
  · rintro ⟨u,v,h⟩
    exact polar_test t u v h

end PrimeOrb.QuaternionScan
end

#print axioms PrimeOrb.QuaternionScan.polar
#print axioms PrimeOrb.QuaternionScan.centered
#print axioms PrimeOrb.QuaternionScan.polar_test
#print axioms PrimeOrb.QuaternionScan.two_sided
#print axioms PrimeOrb.QuaternionScan.polar_iff
