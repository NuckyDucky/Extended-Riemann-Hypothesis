import StripDensity
import OrbLogFee
import StripMoving

/-! ## Extend priced sensor families by successive level comparisons -/
noncomputable section
namespace OrbArithmetic.Rungs
open Filter Real Topology NumberField FieldTarget
open OAI.NumberTheory.Transcendence.Tensor OAI.NumberTheory.Transcendence.Arith
open OAI.NumberTheory.ExtendedRiemannHypothesis
open Primes Activation Activation.High
open OrbArithmetic.Windows
open PrimeOrb.Strips
open scoped Classical
set_option linter.concreteInstances false
set_option maxRecDepth 6000
set_option maxHeartbeats 950000

variable {K L A : Type} [Field K] [NumberField K] [Field A] [IsAlgClosed A]
  {n q d : ℕ} {P : ScaleParams} {s : Scale q P}
  {H : ColdPrice A} {i : K →+* A} {V : View Plane L} {S T : Sensors (𝓞 K) L}
  {z : Fin n → L → 𝓞 K} {B : Band} {a b h x R U : ℝ} {j : ℕ}

variable [Finite L] [Nonempty L] [NeZero n] [Sensors.Law]
  {g : Gal(K/ℚ)} {C : ℝ}

theorem sweepStep {w : ℕ} {v : ℝ} (hw : 0 < w) (le : w ≤ d)
    (hv : 0 < v) (len_eq : PrimeOrb.Strips.length w x / d = v)
    (heat : Gain.Thermal) (hPF : H.ProductFormulaAt i) (_hd : 0 < d)
    (hx : 0 < x) (hR : 1 ≤ R) (pay : Sweep.amount w x v R < U)
    (ha : Density d (primeWeight g)) (den : Density d (primeWeight (1 : Gal(K/ℚ))))
    (hh : 0 ≤ h) (width : ∀ j l, WidthLE (z j l) h)
    (eligible : ∀ l, Eligible s g V S (z l)) (keep : Preserves S T)
    (back : Held T z B x j) (below : ∀ u ∈ B.carrier, u < 1 / s.b)
    (len : h + (R+j*v) < s.m*(s.core.logLength/d) + B.logLength/d) :
    ∃ (W : Sensors (𝓞 K) L) (D : Band), Preserves S W ∧ Held W z D x (j+1) ∧
      (∀ u ∈ D.carrier, u < 1 / s.b) ∧
      D.logLength / d = B.logLength / d + v ∧
      W.bar V (H.global i) ≤ T.bar V (H.global i) + ((U-Sweep.amount w x v R)*drop x j +
        Sweep.payment w x v R j)*n := by
  have hn : 0 < (n:ℝ) := by exact_mod_cast NeZero.pos n
  have wp : 0 < (w:ℝ) := by exact_mod_cast hw
  obtain ⟨u,hu,charged⟩ := Sensors.Law.exists_charged T V (H.global i)
  have space := mul_pos (mul_pos (sub_pos.mpr pay) (pos_drop j hx)) hn
  obtain ⟨b,hb,hb1,hbB,old,enough⟩ := choose ha den len u space hx j
  obtain ⟨D,eq,hlen⟩ := append_below B (mul_pos (pos_ratio w x) hb)
    (mul_lt_of_lt_one_left hb (lt_ratio wp hx)) hbB
  let W := pack z x j (left_pos w j hx hb) hb
  refine ⟨T ++ W,D,fun _ _ a => (keep a).inl W,back.extend hx w hb eq,?_,?_,?_⟩
  · intro y hy
    rw [eq] at hy
    exact hy.elim (fun hy => hy.2.trans_lt hb1) (below y)
  · rw [hlen,log_mul (pos_ratio w x).ne' hb.ne',PrimeOrb.Strips.ratio,log_exp,
        ← len_eq]
    ring
  · have dis : Disjoint s.core.carrier B.carrier :=
      Set.disjoint_left.mpr fun y h1 h2 =>
        (below y h2).not_ge (s.regL.subset (s.regL.core_subset h1)).1
    have big : 1 ≤ (R+j*v) := hR.trans (le_add_of_nonneg_right (by positivity))
    have smaller : left d x j b ≤ left w x j b := by
      have dl : (w:ℝ) ≤ d := by exact_mod_cast le
      have dr : PrimeOrb.Strips.ratio d x ≤ PrimeOrb.Strips.ratio w x := by
        apply exp_le_exp.mpr
        unfold PrimeOrb.Strips.length
        linarith only [mul_le_mul_of_nonneg_right dl hx.le]
      exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right dr (pos_drop j hx).le) hb.le) (by norm_num)
    have cost := one_batch (left_pos w j hx hb) hb (left_le j wp hx hb) hx j heat hPF charged
      hu hh big width (fun l => earn hx (left_pos w j hx hb) hb back keep dis
        (fun y hy => enough y ⟨smaller.trans hy.1,hy.2⟩) (eligible l))
    have pc : peak (left w x j b) b ≤ b := by
      unfold peak
      linarith only [left_pos w j hx hb,hb]
    have paid := (mul_le_mul_of_nonneg_right pc hu).trans old
    have sweep := Sweep.charge wp hx j hb n v R
    change 4*exp (-((R+j*v)-1))*n*tilt x j *
      log ((left w x j b+peak (left w x j b) b) / left w x j b) ≤ _ at sweep
    unfold W
    linarith only [cost,paid,sweep]

theorem sweep {w : ℕ} {v : ℝ} (hw : 0 < w) (le : w ≤ d)
    (hv : 0 < v) (len_eq : PrimeOrb.Strips.length w x / d = v)
    (heat : Gain.Thermal) (hPF : H.ProductFormulaAt i) (hd : 0 < d)
    (hx : 0 < x) (hR : 1 ≤ R) (pay : Sweep.amount w x v R < U)
    (ha : Density d (primeWeight g)) (den : Density d (primeWeight (1 : Gal(K/ℚ))))
    (hh : 0 ≤ h) (width : ∀ j l, WidthLE (z j l) h)
    (eligible : ∀ l, Eligible s g V S (z l)) (keep : Preserves S T)
    (back : Backs T z B 0) (below : ∀ v ∈ B.carrier, v < 1 / s.b)
    (len : h + R < s.m*(s.core.logLength/d) + B.logLength/d) (target : ℝ) :
    ∃ (W : Sensors (𝓞 K) L) (D : Band) (k : ℕ), Preserves S W ∧ Backs W z D k ∧
      target < D.logLength/d ∧ W.bar V (H.global i) ≤ T.bar V (H.global i) + U*n := by
  have iterate (j : ℕ) :
      ∃ (W : Sensors (𝓞 K) L) (D : Band), Preserves S W ∧ Held W z D x j ∧
        (∀ v ∈ D.carrier, v < 1 / s.b) ∧
        D.logLength/d = B.logLength/d+(j:ℝ)*v ∧
        W.bar V (H.global i) ≤ T.bar V (H.global i) + (U - Sweep.reserve w x v R j -
          (U-Sweep.amount w x v R)*PrimeOrb.Strips.tail x j)*n := by
    induction j with
    | zero => exact ⟨T,B,keep,lift x back,below,by simp,by simp [start,Sweep.amount]⟩
    | succ j ih =>
      obtain ⟨W,D,hkeep,hback,hbelow,hlen,cost⟩ := ih
      have more : h + (R + j*v) < s.m*(s.core.logLength/d) + D.logLength/d := by
        rw [hlen]
        linarith only [len]
      obtain ⟨W',D',hk,hb,hd',hl,hc⟩ := sweepStep hw le hv len_eq heat hPF hd hx hR pay ha den hh width eligible
        hkeep hback hbelow more
      refine ⟨W',D',hk,hb,hd',?_,?_⟩
      · rw [hl,hlen]
        push_cast
        ring
      · rw [← PrimeOrb.Strips.release,← Sweep.step w x hx hv R j] at hc
        linarith only [cost,hc]
  obtain ⟨j,hj⟩ := exists_nat_gt ((target-B.logLength/d)/v)
  rw [div_lt_iff₀ hv] at hj
  obtain ⟨W,D,hk,hb,_,hl,hc⟩ := iterate j
  obtain ⟨k,hk'⟩ := lower_to_backs hb
  refine ⟨W,D,k,hk,hk',?_,?_⟩
  · linarith only [hj,hl]
  · have wp : 0 < (w:ℝ) := by exact_mod_cast hw
    have pos := add_pos (Sweep.reserve_pos wp hx hv R j)
      (mul_pos (sub_pos.mpr pay) (pos_tail x j))
    linarith only [hc,mul_nonneg pos.le (Nat.cast_nonneg (α:=ℝ) n)]

#print axioms sweepStep
#print axioms sweep
end OrbArithmetic.Rungs
