import LayerCover
import LayerCredit

/-! ## The simultaneous gain estimate uses support only from earlier rows -/
noncomputable section
namespace OrbArithmetic.Layers
open Filter Real NumberField FieldTarget
open OAI.NumberTheory.Transcendence.Tensor
open OAI.NumberTheory.ExtendedRiemannHypothesis
open Primes Activation Activation.High Activation.Extraction Activation.LowSensors
open OrbArithmetic.Windows
open scoped Topology Classical
set_option linter.concreteInstances false
set_option maxRecDepth 6000
set_option maxHeartbeats 950000
open MeasureTheory
open OrbArithmetic.Points

namespace Row
variable {c : ℝ} {N : ℕ} (R : Row c N)
variable {i j : Fin N} {I : Finset (Fin N)} {x : ℝ}
variable {K L : Type} [Field K] [NumberField K] {n q d : ℕ} {P : ScaleParams} {s : Scale q P}
  {V : View Plane L} {S : Sensors (𝓞 K) L} {z : Fin n → L → 𝓞 K} {g : Gal(K/ℚ)}
  {C E F τ : ℝ} {D : ℕ}
open private small from OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.High.Seed

lemma deep (hot : R.Runs (HighPoint s d (primeWeight g) F))
    (h : x ∈ (R.band I).carrier) : x < 1 / s.b := by
  have hm : 1 ≤ (s.m:ℝ) := by exact_mod_cast s.m_pos
  exact lt_of_le_of_lt ((R.below hot h).trans
    (le_mul_of_one_le_right (le_trans ((R.band I).pos_of_mem h).le (R.below hot h)) hm))
    (small s)

def fee (c : ℝ) (d D : ℕ) (τ : ℝ) (i : Fin N) := τ + credit c d * ↑(i.val/D)

theorem gain (hD : 2 ≤ D)
    (sup : Supports c d (primeWeight (1 : Gal(K/ℚ))) D)
    (hot : R.Runs (HighPoint s d (primeWeight g) (E+τ)))
    (heq : C*√(log s.m) = E) {l : Fin n} (he : Eligible s g V S (z l))
    (i : Fin N) (k : Fin (R.size i)) {t : ℝ} (ht : 0 ≤ t) :
    let b := R.batch i k
    let r := rad R.pos i
    Gain.Gains (S ++ (R.panel z).lower (fun _ => t)) V (z l)
      ((roof r b i).lower t) (b.left r) (b.right r) (height s d C + fee c d D τ i) := by
  intro b r
  let B := R.band (prior D i)
  have dis : Disjoint s.core.carrier B.carrier :=
    Set.disjoint_left.mpr fun _ h h' =>
      (R.deep hot (I := prior D i) h').not_ge (s.regL.subset (s.regL.core_subset h)).1
  obtain ⟨η,hη,old⟩ := R.backed z (prior D i)
  let T := (R.panel z).lower (fun _ => t)
  obtain ⟨ρ,hρ,cert⟩ := he (S ++ T) (fun _ _ h => h.inl T)
  have hm : 0 < (s.m:ℝ) := by exact_mod_cast s.m_pos
  refine ⟨min ρ η,lt_min hρ hη, gap i*b.left r,mul_pos (gap_pos _) (b.left_pos r),?_⟩
  intro x hx
  have hx₀ := (b.left_pos r).trans_le hx.1
  have hw := R.throughout (i := i) (k := k) (x := x) hx
  have here := hot i _ hw
  rw [HighPoint,exp_log hx₀] at here
  have enough : height s d C + fee c d D τ i ≤ s.m*s.core.weight x (primeWeight g) +
      B.weight x (primeWeight (1 : Gal(K/ℚ))) := by
    have h := mul_le_mul_of_nonneg_left here.2 hm.le
    rw [mul_add,mul_div_cancel₀ _ hm.ne'] at h
    rw [height,heq,fee,← add_assoc,add_assoc _ E]
    exact add_le_add h (sup R i x hx₀ hw)
  obtain ⟨M,tag,weight,places⟩ := select_places s.core B dis g s.m x
  refine ⟨M,tag,enough.trans_eq weight.symm,?_⟩
  intro v hv
  rcases places v hv with ⟨htag,hp,hf⟩ | ⟨htag,hp,hf⟩
  · have cut : s.m < v.resPrime.val := by
      have h : x * s.m < x * v.resPrime.val :=
        lt_of_le_of_lt (mul_le_mul_of_nonneg_right here.1 hm.le)
          ((small s).trans_le (s.regL.subset (s.regL.core_subset (s.core.mem_primes.mp hp))).1)
      exact_mod_cast (mul_lt_mul_iff_right₀ hx₀).mp h
    rw [htag]
    refine ⟨cut.le,?_⟩
    apply Bose.VTag.mono (@cert v hf cut x hx₀ (s.core.mem_primes.mp hp))
    intro f hcert y hy hnear
    exact (below_core i (show y 0 ∈ b.window r from hy) ht).trans
      (hcert y ((b.left_pos r).trans_le hy.1) (le_min_iff.mp hnear).1)
  · rw [htag]
    refine ⟨v.resPrime.property.one_lt.le,?_⟩
    obtain ⟨j,hj,a,ha,hs⟩ := old _ (B.mem_primes.mp hp) l
    have held : (S ++ T).Has ((1 : Gal(K/ℚ)) • z l) (((R.panel z).tent a).lower t) := by
      rw [show (1 : Gal(K/ℚ)) • z l = z l by ext i; simp [Pi.smul_apply], ← ha]
      exact (T.has a).inr S
    apply Bose.VTag.of_tag (held.frobTag V hf)
    intro y hy hnear
    rw [PL.rescale_apply,Tent.mask_profile]
    have hy₀ := (b.left_pos r).trans_le hy.1
    have hp₀ : 0 < (v.resPrime.val : ℝ) := by exact_mod_cast v.resPrime.property.pos
    refine below_prior (prior_le hD hj).1 (show y 0 ∈ b.window r from hy) ht
      (by exact_mod_cast v.resPrime.property.one_lt.le) (hs _ (mul_pos hp₀ hy₀) ?_)
    rw [mul_comm _ (y 0),log_mul hy₀.ne' hp₀.ne',log_mul hx₀.ne' hp₀.ne',
      add_sub_add_right_eq_sub]
    exact (le_min_iff.mp hnear).2
end Row

#print axioms Row.deep
#print axioms Row.gain
end OrbArithmetic.Layers
