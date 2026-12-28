import TowerStep
import HorizonLow

/-! ## Charge an actual low digit using the lower edge of its band

Uses the Prime Orb arithmetic library and OpenAI math revision
0a7d702ba75db81ba09de7600adeefcd637588c1, Apache-2.0.
-/
noncomputable section
namespace OrbArithmetic.Tower
open FieldTarget Filter NumberField Real
open OAI.NumberTheory.ExtendedRiemannHypothesis
open Primes DigitSum Resonance Birth
open OAI.NumberTheory.Transcendence.Tensor (Plane)
set_option maxHeartbeats 900000
set_option maxRecDepth 5000
set_option linter.concreteInstances false
variable {K : Type} [Field K] [NumberField K] {sa : ScaleParams}
variable {Q : DigitPrime K} {s : Scale Q.q sa} {H : ColdPrice K} {J : ColdPrice (ZMod Q.q)}
open OrbArithmetic.Thin

open Resonance.Spread
variable {q n : ℕ} {p : Params Q.q} {d : Digit s} {pr : Prec d} {w : ℝ} {F : Profile}

theorem band_min (s : Scale q sa) : ∃ a, IsLeast s.L.carrier a := by
  obtain ⟨j,hj⟩ := s.regL.fundamental.covers 1 zero_lt_one
  exact s.L.isCompact.exists_isLeast ⟨_,hj⟩

def first (s : Scale q sa) : ℝ := (band_min s).choose

lemma least (s : Scale q sa) : IsLeast s.L.carrier (first s) := (band_min s).choose_spec
lemma pos (s : Scale q sa) : 0 < first s := s.L.pos_of_mem (least s).1
lemma bounds (s : Scale q sa) : first s ∈ Set.Icc (1/(s.b:ℝ)) (s.b:ℝ) :=
  s.regL.subset (least s).1

def unitCost (Q : DigitPrime K) (s : Scale Q.q sa) := (1+Initial.height Q)/(first s / s.m)*2

/-- Keep the same low signal, band, destination and cell. Replace the
recorded lower endpoint of its band by the actual minimum. -/
def adjusted (r : Spread.Realization Q p n) (s : Scale Q.q sa) (j : Fin n) : Low Q r.T.E := { r.lows s j with
  s := first s / p.k
  s_pos := div_pos (pos s) (by exact_mod_cast p.k_pos)
  s_le := by
    intro f hf
    change f ∈ (s.L.div (by exact_mod_cast p.k_pos : (0:ℝ)<p.k)).carrier at hf
    rw [Band.mem_carrier_div] at hf
    exact (div_le_iff₀' (by exact_mod_cast p.k_pos)).mpr ((least s).2 hf) }

variable {D : ℕ}
lemma adjusted_low (r : Spread.Realization Q p n)
    (low : LowOK r.T.view n (r.lows s) (standard s) ((s.m:ℝ)^D)) :
    LowOK r.T.view n (adjusted r s) (standard s) ((s.m:ℝ)^D) ∧
    LowOK r.T.view n (adjusted r s) ((1+Initial.height Q)/(first s / p.k)*2) ((s.m:ℝ)^D) := by
  have mono (j : Fin n) : (r.lows s j).s ≤ (adjusted r s j).s :=
    div_le_div_of_nonneg_right (bounds s).1 (Nat.cast_nonneg p.k)
  have diff (j : Fin n) : (adjusted r s j).budget ≤ (r.lows s j).budget := by
    apply mul_le_mul_of_nonneg_right
    · exact div_le_div_of_nonneg_left
        (add_nonneg zero_le_one (r.lows s j).h_nonneg) (r.lows s j).s_pos (mono j)
    exact div_nonneg (MeasureTheory.integral_nonneg fun _ => le_max_right ..) (r.lows s j).v_pos.le
  have ok : LowOK r.T.view n (adjusted r s) (standard s) ((s.m:ℝ)^D) :=
    ⟨low.holds,(Finset.sum_le_sum fun j _ => diff j).trans low.budget,low.card,low.v_le,
      fun j => (inv_anti₀ (r.lows s j).s_pos (mono j)).trans (low.inv_s_le j),low.card_S_le⟩
  refine ⟨ok, { ok with budget := ?_ }⟩
  simpa [nsmul_eq_mul,adjusted,Spread.Realization.lows,Spread.Entry.lows] using!
    Finset.sum_le_sum (s := Finset.univ) fun j _ => (adjusted r s j).budget_le

#print axioms band_min
#print axioms adjusted_low
end OrbArithmetic.Tower
