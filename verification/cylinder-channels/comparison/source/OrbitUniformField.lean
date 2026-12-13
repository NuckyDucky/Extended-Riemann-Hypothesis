import OrbitCapacity
import OrbitHorizon
import Mathlib.Analysis.Real.Sqrt

/-!
# One base cutoff for all exponents

Use the diagonal from OrbitHorizon at the positive floor 2/√(R+1).
Packing bounds every exponent that supports a regular shift band by
half of R+1. This includes the exponent of a supplied digit frame.
The argument is abstract in the family of prime weights.
-/
namespace FieldTarget.OrbitUniformField

open Real Filter OrbitHorizon OrbitRecenter
open OrbitRescale (exponent)
open scoped Topology
open OAI.NumberTheory.ExtendedRiemannHypothesis.Primes

variable {ι : Type*} {q d b J : ℕ} {w : ι → Nat.Primes → ℝ} {c : ℝ}

theorem fits {R : ℕ} {H : Band} (hb : 2 ≤ b) (hc : 2 / √((R:ℝ)+1) ≤ c)
    (hH : RegularH b (b^J) c H) : 2*J ≤ R+1 := by
  have hp : 0 < (R:ℝ)+1 := by positivity
  have h := OrbitCapacity.packing hb (lt_of_lt_of_le (by positivity) hc) hH
  have hh := (mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (by positivity) hc 2) (Nat.cast_nonneg J : (0:ℝ) ≤ J)).trans h
  rw [div_pow, Real.sq_sqrt hp.le, div_mul_eq_mul_div, div_le_iff₀ hp] at hh
  exact_mod_cast (show 2*(J:ℝ) ≤ R+1 by linarith only [hh])

private theorem frame_base {A t : ℕ} (hb : 2 ≤ b) (f : Frame A J q b t) : 2 ≤ t := by
  by_contra! ht
  have h := f.pos
  obtain rfl : t = 1 := by omega
  have he := f.center
  rw [power] at he
  have hr := f.room
  simp only [Nat.cast_one,one_pow,Xval,mul_one] at he hr
  have hb' : 1 < (b:ℝ) := by exact_mod_cast (show 1 < b from hb)
  have hgt := pow_lt_pow_right₀ hb' (show 1 < 2*J+100 by omega)
  rw [pow_one] at hgt
  exact hgt.not_ge (he.le.trans hr)

/-- The image test is conditional on the given frame. No choice of
frame or lower bound on its auxiliary base is added to the statement. -/
def Digit (q d : ℕ) (w : ι → Nat.Primes → ℝ) (b : ℕ) (c : ℝ) : Prop :=
  ∀ A J n : ℕ, let t := q^n
    Frame A J q b t →
    ∀ L core H, RegularL t (t ^ exponent A J) q L core →
      RegularH t (t ^ exponent A J) c H →
      ∀ i : ι, ∃ y ∈ (fun s : ℝ => factor A J b t * s) '' H.carrier,
        y ∈ Set.Icc (1/(b:ℝ)) b ∧
        core.weight (y / Xval b (b^J)) (w i) < log q/d + (t:ℝ)/(t ^ exponent A J : ℕ)

variable [Nonempty ι]

theorem joint (hq : 2 ≤ q)
    (h : ∀ J : ℕ, 0 < J → ∀ c : ℝ, 0 < c → OrbitRange.Bound q J d c w) :
    ∃ f : ℕ → ℝ, (∀ b, 0 < f b) ∧ Tendsto f atTop (𝓝 0) ∧
      ∀ᶠ b : ℕ in atTop, ∀ c : ℝ, f b ≤ c →
        (∀ J : ℕ, Raw q d w b J c ↔ 0 < J) ∧ Digit q d w b c := by
  obtain ⟨k,R,_,ht,_,boxes⟩ := OrbitHorizon.floors hq h
    (fun n _ _ => 2/√((n:ℝ)+1)) (by intros; positivity)
  refine ⟨fun b => 2/√((R b:ℝ)+1),fun _ => by positivity,?_,?_⟩
  · have hr : Tendsto (fun b => (R b:ℝ)) atTop atTop :=
      tendsto_natCast_atTop_atTop.comp ht
    have h' : Tendsto (fun b => (R b:ℝ)+1) atTop atTop :=
      tendsto_atTop_mono (fun _ => le_add_of_nonneg_right zero_le_one) hr
    exact tendsto_const_nhds.div_atTop (Real.tendsto_sqrt_atTop.comp h')
  filter_upwards [eventually_ge_atTop 2, ht.eventually (eventually_ge_atTop 2)] with b hb hR c hc
  have box (A J : ℕ) (ha : 2 ≤ A) (ha' : A ≤ R b) (hj : J ≤ R b) :=
    boxes b A J ha ha' hj c hc
  constructor
  · intro J
    by_cases hj : J ≤ R b
    · exact (box 2 J le_rfl hR hj).raw
    have hj' : 0 < J := by omega
    refine ⟨fun _ => hj',?_⟩
    dsimp only [Raw]
    intro _ u hu L core H hL hH
    have hh := fits (R := R b) hb hc hH
    omega
  · dsimp only [Digit]
    intro A J n f L core H hL hH
    have hE := fits (R := R b) (frame_base hb f) hc hH
    have ha := f.large
    rw [OrbitRescale.split ha] at hE
    have hj : J ≤ A*J := Nat.le_mul_of_pos_left J (by omega)
    obtain ⟨m,g,cap⟩ := (box A J ha (by omega) (by omega)).cap
    have e := Frame.unique hq g f
    subst m
    exact cap L core H hL hH

theorem uniform (hq : 2 ≤ q)
    (h : ∀ J : ℕ, 0 < J → ∀ c : ℝ, 0 < c → OrbitRange.Bound q J d c w) :
    ∃ f : ℕ → ℝ, (∀ b, 0 < f b) ∧ Tendsto f atTop (𝓝 0) ∧
      ∀ᶠ b : ℕ in atTop, ∀ c : ℝ, f b ≤ c → ∀ J : ℕ, Raw q d w b J c ↔ 0 < J := by
  obtain ⟨f,hf,ht,all⟩ := joint hq h
  refine ⟨f,hf,ht,?_⟩
  filter_upwards [all] with b hb c hc
  exact (hb c hc).1

theorem constant (hq : 2 ≤ q)
    (h : ∀ J : ℕ, 0 < J → ∀ c : ℝ, 0 < c → OrbitRange.Bound q J d c w) (hc : 0 < c) :
    ∀ᶠ b : ℕ in atTop, ∀ J : ℕ, Raw q d w b J c ↔ 0 < J := by
  obtain ⟨f,_,ht,all⟩ := uniform hq h
  filter_upwards [all,ht.eventually (gt_mem_nhds hc)] with b hb hf
  exact hb c hf.le

end FieldTarget.OrbitUniformField

#print axioms FieldTarget.OrbitUniformField.fits
#print axioms FieldTarget.OrbitUniformField.Digit
#print axioms FieldTarget.OrbitUniformField.joint
#print axioms FieldTarget.OrbitUniformField.uniform
#print axioms FieldTarget.OrbitUniformField.constant
