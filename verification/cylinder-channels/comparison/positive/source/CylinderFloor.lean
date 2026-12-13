/-
The digit induction and carry construction use the components of OpenAI math,
revision 0a7d702ba75db81ba09de7600adeefcd637588c1, Apache-2.0.
See DigitSum/Carry.lean and DigitSum/UnboundedGain.lean. Here the number
of lanes is prescribed up to a threshold. We keep an explicit gain after the carry.
-/
import OAI.NumberTheory.ExtendedRiemannHypothesis.DigitSum.Diagonal
import OAI.NumberTheory.ExtendedRiemannHypothesis.DigitSum.Successor
import OAI.NumberTheory.ExtendedRiemannHypothesis.DigitSum.Carry
import OAI.NumberTheory.ExtendedRiemannHypothesis.Read.FreeCost
import OrbitDigit
import OrbitSurplus
import OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Pulse
import OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Fan.Theorem

namespace FieldTarget.CylinderFloor
open Filter NumberField Real
open OAI.NumberTheory.ExtendedRiemannHypothesis
open OAI.NumberTheory.ExtendedRiemannHypothesis.Primes
open OAI.NumberTheory.ExtendedRiemannHypothesis.DigitSum
open OAI.NumberTheory.Transcendence.Tensor (Plane)
open private carryOverhead carryWidth_nonneg Box exists_carry gain_bound admissible close from
  OAI.NumberTheory.ExtendedRiemannHypothesis.DigitSum.Carry

attribute [local instance] readKnowledge

noncomputable section

variable {K : Type} [Field K] [NumberField K] {sa : ScaleParams}

/-- The coefficient of the extra digit count in the geometric estimate. -/
def rate (Q : DigitPrime K) : ℝ := apertureMass * log Q.q / 100

theorem rate_pos (Q : DigitPrime K) : 0 < rate Q := by
  have := apertureMass_pos
  have := log_q_pos Q
  unfold rate
  positivity

private theorem finite_carry (r t : ℝ) {v : ℝ} (hv : 0 < v) :
    ∀ᶠ m : ℕ in atTop, r + t * slack m ≤ v * extra m :=
  OrbitSurplus.reserve r t hv

private theorem finite_width (Q : DigitPrime K) {C : ℝ} (h : Q.c < C) :
    ∀ᶠ m : ℕ in atTop, outputWidth Q m ≤ m * Q.c + C * √(log m) := by
  filter_upwards [OrbitSurplus.width Q.c_pos.le h (2 * Q.C + log 2)] with m hm
  simp only [outputWidth, extra, add_mul, add_assoc]
  exact add_le_add_right hm _

/-- Save any fixed fraction below the main coefficient, after paying
for both the read and the carries. -/
private theorem after_carry (Q : DigitPrime K) (D : ℕ) {v : ℝ} (hv : v < rate Q) :
    ∀ᶠ s in Scale.large Q.q sa, ∃ r : ReadFrame, r.Good ∧
      v * extra s.m ≤ quota Q s D s.N - s.N * log Q.q * r.F.mass -
        log (Nat.card (Box Q s)) := by
  have hq := log_q_pos Q
  filter_upwards [Scale.tendsto_m.eventually (finite_carry
    (2 * penalty Q D + log Q.q + Module.finrank ℚ K * (carryOverhead Q + log 3))
    (Module.finrank ℚ K) (sub_pos.mpr hv))] with s hs
  have hN : (0 : ℝ) < s.N := by exact_mod_cast s.m_pos.trans_le s.m_le_N
  obtain ⟨r,hr,h⟩ := ReadFrame.exists_good (one_div_pos.mpr hN)
  refine ⟨r,hr,?_⟩
  rw [← sub_le_iff_le_add', le_div_iff₀ hN] at h
  have hc : log (Nat.card (Box Q s)) ≤
      Module.finrank ℚ K * (slack s.m + carryOverhead Q + log 3) :=
    log_card_widthBox_le K (carryWidth_nonneg _ _)
  rw [quota, credit_end]
  unfold rate at hs
  linear_combination hs + log Q.q * h + hc

def Witness (Q : DigitPrime K) (H : ColdPrice K) (J : ColdPrice (ZMod Q.q))
    (C : ℕ) (s : Scale Q.q sa) (v : ℝ) (n : ℕ) : Prop :=
  ∃ (_ : NeZero n) (E : Type) (_ : Finite E) (_ : Nonempty E)
    (ι : Type) (_ : Fintype ι) (V : View Plane E) (lows : ι → Low Q E)
    (y : Fin n → E → 𝓞 K),
    Admissible Q s C V lows y ∧ v * extra s.m ≤ gain H J V lows y

/-- A single size budget works for every subcritical rate. At each sufficiently
large scale every sufficiently large lane count can be prescribed. -/
theorem floor_rate (Q : DigitPrime K) (hq : 1000000 ≤ Q.q) (P : ScaleParams)
    (H : ColdPrice K) (J : ColdPrice (ZMod Q.q)) :
    ∃ C : ℕ, ∀ v < rate Q, ∀ᶠ s in Scale.large Q.q P,
      ∀ᶠ n : ℕ in atTop, Witness Q H J C s v n := by
  obtain ⟨D, hd⟩ := FieldTarget.OrbitDigit.digit Fan.splitting Resonance.pulse Q hq P H J
  obtain ⟨C, hC⟩ := exists_nat_gt (max Q.c (D + 3 : ℝ))
  rw [max_lt_iff] at hC
  refine ⟨C, fun v hv => ?_⟩
  filter_upwards [hd, eventually_fits Q D, after_carry Q D hv,
    Scale.tendsto_m.eventually (finite_width Q hC.1)]
    with s hs fit hw hy
  obtain ⟨r, hr, hgain⟩ := hw
  filter_upwards [eventually_gt_atTop 0,
    eventually_all.mpr fun d => hs d _ hr.aperture_profile] with n hn h
  let : NeZero n := ⟨hn.ne'⟩
  have full : ∀ j, s.m ≤ j → j ≤ s.N → Attainable Q s H J D r n j := by
    intro j hlo
    induction j, hlo using Nat.le_induction with
    | base => exact fun _ => attainable_initial fit hr
    | succ j hlo ih =>
      intro hj
      obtain ⟨_,_,_,_,_,_,_,_,_,digit⟩ := h ⟨j,hlo,hj⟩
      exact (ih (Nat.le_of_lt hj)).step fit hr digit
  obtain ⟨E,_,_,ι,_,V,a,y,w,prog⟩ := full _ s.m_le_N le_rfl
  obtain ⟨c,hc⟩ := exists_carry prog.width
  exact ⟨inferInstance, _, inferInstance, inferInstance, ι, inferInstance,
    close V r c, _, _, admissible prog hr hc C (by exact_mod_cast hC.2.le) hy,
    hgain.trans (gain_bound prog c)⟩

theorem exceeds {q : ℕ} (P : ScaleParams) {v : ℝ} (hv : 0 < v) (B : ℝ) :
    ∀ᶠ s in Scale.large q P, B < v * extra s.m := by
  filter_upwards [Scale.tendsto_m.eventually (finite_carry (B+1) 0 hv)]
    with s hs
  linarith only [hs]

end
end FieldTarget.CylinderFloor

#print axioms FieldTarget.CylinderFloor.rate_pos
#print axioms FieldTarget.CylinderFloor.floor_rate
#print axioms FieldTarget.CylinderFloor.exceeds
