import RayFull
import RayTwin

/-! ## Transport an upper estimate at earlier scales into the tail -/
noncomputable section
namespace OrbArithmetic.Sharp
open Filter Real Finset MeasureTheory
open OAI.NumberTheory.ExtendedRiemannHypothesis Primes
open scoped Classical Topology
set_option maxHeartbeats 900000
set_option maxRecDepth 6000
set_option linter.concreteInstances false

open NumberField Points

def envelope (P : ℕ) (t : ℝ) := (max 1 t)^P / floorScale t

def earlier (K : Type) [Field K] [NumberField K] (P : ℕ) (h Z T : ℝ) :=
  ∀ y ≤ T-1, ∀ g : Gal(K/ℚ),
    inc (ordinary g) y h - center K h ≤ Z * envelope P y

variable {T t h y z u R A Z : ℝ} {P N : ℕ}
variable {K : Type} [Field K] [NumberField K]

lemma env_pos (P : ℕ) (x : ℝ) : 0 < envelope P x := by
  have := scale_pos x
  unfold envelope
  positivity

lemma env_large (P : ℕ) (ht : 1 ≤ t) : envelope P t = loss P t := by
  rw [envelope,max_eq_right ht,loss]

lemma env_shift (P : ℕ) (ht : 1 ≤ T) (yt : y ≤ T) (lower : T ≤ y+(R+A+u)) :
    envelope P y ≤ loss P T * floorScale (R+A) * floorScale u := by
  have t := zero_lt_one.trans_le ht
  have h := scale_pos y
  calc
    _ ≤ T^P * (1/floorScale y) := by
      rw [← mul_div_assoc,mul_one,envelope]
      exact div_le_div_of_nonneg_right (pow_le_pow_left₀ (by positivity) (max_le ht yt) P) h.le
    _ ≤ T^P * (floorScale (R+A+u)/floorScale T) :=
      mul_le_mul_of_nonneg_left (scale_shift lower) (by positivity)
    _ = _ := by rw [scale_add (R+A),loss];ring

lemma pool_inc (K : Type) [Field K] [NumberField K] (t a : ℝ) :
    inc (pooled K) t a = ∑ g : Gal(K/ℚ), inc (ordinary g) t a := by
  unfold inc cut pooled
  rw [sum_sub_distrib,sum_comm (s := Sharp.lower (t+a)),sum_comm (s := Sharp.lower t)]

lemma N_inc (w : Weight) (t h : ℝ) (N : ℕ) :
    inc w t (N*h) = ∑ i ∈ range N, inc w (t+i*h) h := by
  induction N with
  | zero => simp [inc]
  | succ N ih =>
    rw [sum_range_succ,← ih,Nat.cast_succ,add_mul,one_mul]
    unfold inc
    rw [← add_assoc t (↑N*h) h]
    ring

def tailRate (K : Type) [Field K] [NumberField K] (N : ℕ) (R A : ℝ) :=
  (N:ℝ) * Module.finrank ℚ K * floorScale (R+A)

lemma tailRate_nonneg : 0 ≤ tailRate K N R A := by
  have := scale_pos (R+A)
  unfold tailRate
  positivity

variable [IsGalois ℚ K]
lemma high_tail (s : Late h T) (d : Width h R A N) (al : A ≤ log T)
    (hz : z ∈ Set.Icc (T-R) T) (hu : reach T ≤ u) (hZ : 0 ≤ Z)
    (past : earlier K P h Z T) :
    inc (pooled K) (z-A-u) (2*A) ≤ 2*A +
      tailRate K N R A * Z * loss P T * floorScale u := by
  have each (i : ℕ) (hi : i ∈ range N) :
      inc (pooled K) (z-A-u+i*h) h ≤ h +
        (Module.finrank ℚ K:ℝ)*(Z*(loss P T * floorScale (R+A) * floorScale u)) := by
    have ih : (i:ℝ)*h ≤ N*h := mul_le_mul_of_nonneg_right
      (by exact_mod_cast (mem_range.mp hi).le) s.sh.le
    have iu := mul_nonneg (Nat.cast_nonneg (α := ℝ) i) s.sh.le
    have y : z-A-u+i*h ≤ T-1 := by
      unfold reach at hu
      linarith only [iu,ih,hz.2,d.equal,al,hu,s.log1]
    have lo : T ≤ (z-A-u+i*h)+(R+A+u) := by linarith only [hz.1,iu]
    have cmp (g : Gal(K/ℚ)) :
        inc (ordinary g) (z-A-u+i*h) h ≤ center K h +
          Z*(loss P T * floorScale (R+A) * floorScale u) := by
      exact sub_le_iff_le_add'.mp ((past _ y g).trans (mul_le_mul_of_nonneg_left
        (env_shift _ s.one (by linarith only [y]) lo) hZ))
    rw [pool_inc]
    refine (sum_le_sum (s := univ) (fun g _ => cmp g)).trans_eq ?_
    rw [sum_add_distrib,sum_center,sum_const,card_univ,← Nat.card_eq_fintype_card,
      IsGalois.card_aut_eq_finrank,nsmul_eq_mul]
  rw [d.equal,N_inc]
  refine (sum_le_sum each).trans_eq ?_
  rw [sum_const,card_range,nsmul_eq_mul,tailRate]
  ring

#print axioms env_shift
#print axioms pool_inc
#print axioms N_inc
#print axioms high_tail
end OrbArithmetic.Sharp
