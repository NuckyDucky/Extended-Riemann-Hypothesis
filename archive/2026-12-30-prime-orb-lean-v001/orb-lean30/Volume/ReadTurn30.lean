import Mathlib.Tactic.LinearCombination
import OrbVolumePrice
import BridgeFirst

noncomputable section
namespace PrimeOrb.Paper
open FieldTarget CylinderWeilTrace Filter Real NumberField Finset MeasureTheory
open FieldTarget.PrimePairs
open FieldTarget.PrimePairs.RelativeSelector AggregateReceiver IntermediateField
open PrimeHorn PrimeHorn.CylinderAudit
open SuperZetaResearch.Discriminant23SplitMass SuperZetaResearch.LiuComparison DyadicPrimeWindow
open OAI.NumberTheory.ExtendedRiemannHypothesis Primes
open OrbArithmetic OrbArithmetic.Points OrbArithmetic.Windows
open scoped Topology Classical
set_option maxHeartbeats 2200000
set_option maxRecDepth 8500
set_option linter.concreteInstances false
local notation "K₀" => Discriminant23GaloisField

def tagMark30 (k : ℕ) : ℝ := ClassRows.mark (Sextic.tag23 k)

lemma label_mark30 (p : Nat.Primes) : tagMark30 p.val = (Swap29.N (label p) : ℝ) - 2 := by
  have h := class_mark (Sextic.tag23 p.val)
  rw [defect_eq] at h
  unfold tagMark30 label
  linarith

/-- The choice of the turn precedes the universal prime quantifier. -/
theorem one30 : ∃ x : S K₀, ∀ p : Nat.Primes, p.val ≠ 23 →
    tagMark30 p.val = defect (label p) / 6 - 2 ∧
    primeWeight x.val p = derivedAverage K₀ p ∧
    derivedAverage K₀ p = dLog p / 36 * defect ((label p)^2) ∧
    derivedAverage K₀ p = dLog p / 2 * max (tagMark30 p.val) 0 := by
  obtain ⟨x,hx⟩ := one_turn
  refine ⟨x,?_⟩
  intro p hp
  refine ⟨(class_mark (Sextic.tag23 p.val)).symm,congrFun hx.symm p,?_,?_⟩
  · rw [turn_prime p hp (label p) rfl]
    ring
  rw [turn_prime p hp (label p) rfl,defect_eq,label_mark30,label,← turnPositive]
  ring

def b30 (k : ℕ) : ℝ :=
  if k.Prime ∧ k ≠ 23 then tagMark30 k * log k else 0

lemma b30_eq (n : ℕ) : b30 n = discriminant23PrimeLogWeight n := by
  rw [← signedPrimeCoefficient_mul_log (fun _ hp => chooseSexticPlaces hp)]
  by_cases h : n.Prime ∧ n ≠ 23
  · let p : Nat.Primes := ⟨n,h.1⟩
    rw [b30,ite_eq_left h]
    change tagMark30 p.val * log p.val =
      signedPrimeCoefficient (fun _ hp => chooseSexticPlaces hp) p.val * log p.val
    rw [signed_prime _ p h.2]
    exact congrArg (fun t : ℝ => t*log p.val) (class_mark (Sextic.tag23 p.val)).symm
  simp [b30,h,signedPrimeCoefficient]

lemma factor30 {k : ℕ} (hk : 0 < k) :
    cellFactor k = 2*(1/√(k:ℝ) - 1/√((k+1:ℕ):ℝ)) := by
  have ha (t : ℝ) (ht : 0 < t) : exp (-(1/2)*log t) = 1/√t := by
    have h : exp ((1/2)*log t) = √t := by
      symm
      apply (Real.sqrt_eq_iff_eq_sq ht.le (exp_pos _).le).mpr
      rw [sq, ← exp_add, show (1/2)*log t+(1/2)*log t=log t by ring,exp_log ht]
    rw [neg_mul,exp_neg,h,one_div]
  rw [cellFactor,cellEnd,cellEnd,ha _ (by positivity),ha _ (by positivity)]

theorem read30 :
    (∀ k : ℕ, 0 < k →
      cellNet k = ∑ n ∈ Ioc (k/2) k, b30 n ∧
      posBlock (cellEnd k) (cellEnd (k+1)) = cellFactor k * max (cellNet k) 0 ∧
      negBlock (cellEnd k) (cellEnd (k+1)) = cellFactor k * max (-cellNet k) 0) ∧
    (∀ p : Nat.Primes, p.val ≠ 23 →
      cellNet p.val - cellNet (p.val-1) = tagMark30 p.val * log p.val ∧
      6 * derivedAverage K₀ p = 3*((p.val:ℝ)-1)/(p.val:ℝ)^2 *
        max (cellNet p.val-cellNet (p.val-1)) 0) := by
  constructor
  · intro k hk
    rw [cellNet_eq hk,(cellVolumes hk).1,(cellVolumes hk).2]
    refine ⟨?_,mul_comm _ _,mul_comm _ _⟩
    rw [← Ico_add_one_add_one_eq_Ioc,sum_Ico_eq_sub _ (by omega)]
    unfold shellScore
    simp only [b30_eq]
  intro p hp
  refine ⟨by rw [cellMark p hp,label_mark30],?_⟩
  rw [turn_prime p hp (label p) rfl,defect_eq]
  have h := volumeWeight_eq p hp
  unfold volumeWeight at h
  linear_combination -h

private theorem separation30 {P N P' N' Q R Q' R' D E ε η L : ℝ}
    (hD : 0 < D) (hE : 0 < E) (hL : 0 < L)
    (he : |P'-P| + |N'-N| ≤ ε) (hf : |Q'-Q| + |R'-R| ≤ η)
    (ht : ε/D + η/E < L/2)
    {m n : ℤ} (hne : m ≠ n)
    (htrue : (P-N)/D - (Q-R)/E = m*L) :
    let measured := (P'-N')/D - (Q'-R')/E
    |measured - m*L| < |measured - n*L| := by
  let measured := (P'-N')/D - (Q'-R')/E
  have hb : |measured - m*L| < L/2 := by
    rw [← htrue, show measured - ((P-N)/D - (Q-R)/E) =
        ((P'-P)-(N'-N))/D - ((Q'-Q)-(R'-R))/E by unfold measured; ring]
    apply lt_of_le_of_lt (abs_sub _ _)
    rw [abs_div, abs_div, abs_of_pos hD, abs_of_pos hE]
    exact lt_of_le_of_lt (add_le_add (div_le_div_of_nonneg_right ((abs_sub _ _).trans he) hD.le)
      (div_le_div_of_nonneg_right ((abs_sub _ _).trans hf) hE.le)) ht
  have sep : L ≤ |(m:ℝ)*L - n*L| := by
    rw [← sub_mul, abs_mul,abs_of_pos hL]
    have h : 1 ≤ |(m:ℝ) - n| := by
      exact_mod_cast (show (1:ℤ) ≤ |m-n| by
        have hpos : 0 < |m - n| := abs_pos.mpr (sub_ne_zero.mpr hne)
        omega)
    exact le_mul_of_one_le_left hL.le h
  have htri := abs_sub (measured - (n:ℝ)*L) (measured - (m:ℝ)*L)
  rw [show measured - (n:ℝ)*L - (measured - (m:ℝ)*L) = m*L - n*L by ring] at htri
  change |measured - m*L| < |measured - n*L|
  linarith

attribute [local instance 3000] instDecidableEqFin
lemma inj30 : Function.Injective (fun t : ClassRows.Tag => Swap29.N (representative t) - 2) := by
  intro t u
  simp only [rep_rows]
  fin_cases t <;> fin_cases u <;> decide +kernel

def P30 (k : ℕ) := posBlock (cellEnd k) (cellEnd (k+1))
def N30 (k : ℕ) := negBlock (cellEnd k) (cellEnd (k+1))

/-- With genuine block measurements the true class is the unique nearest
class, including the p=2 boundary where the preceding cell has index one. -/
theorem noise30 (p : Nat.Primes) (hp : p.val ≠ 23) {P N ε : ℕ → ℝ}
    (he : ∀ k ∈ ({p.val,p.val-1} : Finset ℕ), |P k-P30 k| + |N k-N30 k| ≤ ε k)
    (ht : ε p.val / cellFactor p.val + ε (p.val-1) / cellFactor (p.val-1) < log p.val / 2)
    (t : ClassRows.Tag) (hne : Sextic.tag23 p.val ≠ t) :
    let measured := (P p.val-N p.val)/cellFactor p.val -
      (P (p.val-1)-N (p.val-1))/cellFactor (p.val-1)
    |measured - tagMark30 p.val * log p.val| < |measured - ClassRows.mark t * log p.val| := by
  have eq (v : ClassRows.Tag) : ClassRows.mark v = ((Swap29.N (representative v)-2:ℤ):ℝ) := by
    rw [← class_mark v,defect_eq]
    push_cast
    ring
  unfold tagMark30
  rw [eq,eq]
  have h2 := p.property.two_le
  have hl : 0 < log (p.val:ℝ) := log_pos (by exact_mod_cast p.property.one_lt)
  apply separation30 (cellFactor_pos p.property.pos) (cellFactor_pos (k:=p.val-1) (by omega)) hl
    (he p.val (by simp)) (he (p.val-1) (by simp)) ht (inj30.ne hne)
  change cellNet p.val - cellNet (p.val-1) = _
  rw [cellMark p hp,label]
  simp only [Int.cast_sub,Int.cast_ofNat]

#print axioms noise30
#print axioms one30
#print axioms b30_eq
#print axioms factor30
#print axioms read30
end PrimeOrb.Paper
end

noncomputable section
namespace PrimeOrb.Paper
open Filter Real Finset NumberField MeasureTheory FieldTarget FieldTarget.PrimePairs
open AggregateReceiver PrimeHorn SuperZetaResearch.Discriminant23SplitMass
open SuperZetaResearch.LiuComparison DyadicPrimeWindow
open OAI.NumberTheory.Transcendence.Tensor
open OAI.NumberTheory.ExtendedRiemannHypothesis Primes
open Activation Activation.High Activation.Extraction Activation.LowSensors
open OrbArithmetic OrbArithmetic.Points OrbArithmetic.Windows OrbArithmetic.Common
open FieldTarget.WordTrial
open scoped Topology Classical
set_option maxHeartbeats 2500000
set_option maxRecDepth 7600
set_option linter.concreteInstances false
local notation "K₀" => Discriminant23GaloisField
variable {q : ℕ} {P : ScaleParams}
attribute [local instance] Mask.law LocalData.envelope Sensors.law Gain.law readKnowledge


open DigitSum
theorem price30 {Q : DigitPrime K₀} (hq : 1000000 ≤ Q.q)
    {s : Scale Q.q P} {C j : ℕ} (ok : Ready Q (C+j) s)
    {E τ F : ℝ} (he : 0 ≤ E) (ht : 0 ≤ τ)
    (hf : offset 6 E τ + 2*depth (C+j) s.m ≤ F)
    (large : ENNReal.ofReal (4 * lengthNeeded 6 E τ) ≤ volume (badLogs s F))
    {A : Type} [Field A] [IsAlgClosed A] (H : ColdPrice A) (i : K₀ →+* A)
    (hPF : H.ProductFormulaAt i) (J : ColdPrice (ZMod Q.q)) (hred : IsReduction (H.global i) Q.res J)
    {L ι : Type} [Finite L] [Nonempty L] [Fintype ι] {n : ℕ} [NeZero n]
    {V : View Plane L} {lows : ι → Low Q L} {y : Fin n → L → 𝓞 K₀}
    (adm : Admissible Q s C V lows y)
    (narrow : ∀ a l, WidthLE (y a l) (s.m * Q.c + E))
    {β : Type} (f : L → β) (det : ∀ l l', (∀ a, y a l = y a l') → f l = f l') :
    J.center (V.withLows lows ⊔ View.copy finalSite f) ≤
      (H.restrict i).center V + charge lows +
      (n:ℝ) * (1/(s.m:ℝ)^j + 1/(s.b:ℝ)^39 + 3/2 * exp (-τ)) := by
  rw [← volumeSpikes_eq] at large
  have h := volumeGain hq ok he ht hf large H i hPF J hred adm narrow f det
  unfold jointGain at h
  have h' := (div_le_iff₀ (by exact_mod_cast (NeZero.pos n) : 0 < (n:ℝ))).mp h
  linarith

open FieldTarget.CylinderTest FieldTarget.AxisTables IntegerWalk
open OAI.NumberTheory.Transcendence.Tensor.Diagonal.Crossing
theorem cap30 (sep : ∃ C D : ℕ, 0 < D ∧ ∃ᶠ w : ℕ in atTop,
    ∀ (r : ℕ) (t : Fin r → Term w), r ≤ 2^(w/D) → (∀ j, Binary (t j)) → Separates C t)
    (Q : DigitPrime K₀) (hq : 1000000 ≤ Q.q) :
    ∃ (C : ℕ) (E : ℝ) (B d : ℕ), 0 < E ∧ 0 < threshold C E ∧
      ∀ {P : ScaleParams} (s : Scale Q.q P), B ≤ s.b → (log s.m)^d ≤ s.b →
        volume (badLogs s (threshold C E * log s.m)) < ENNReal.ofReal (4 * L₀ E) := by
  obtain ⟨C,D,hD,hs⟩ := sep
  apply one_cap_of_outside _ Q hq
  refine ⟨C+5,D,hD,(hs.and_eventually (eventually_ge_atTop 2)).mono ?_⟩
  rintro w ⟨h,hw⟩ r t hr ht
  exact IntegerWalk.outside_at hw (h r t hr ht)

#print axioms price30
#print axioms cap30
end PrimeOrb.Paper
end

noncomputable section
namespace PrimeOrb.Compare30
open Filter Real NumberField FieldTarget OrbArithmetic
open OAI.NumberTheory.Transcendence.Tensor
open OAI.NumberTheory.ExtendedRiemannHypothesis
open Primes Activation Activation.High Activation.Extraction Activation.LowSensors
open scoped Topology Classical
set_option linter.concreteInstances false
set_option maxRecDepth 6000
set_option maxHeartbeats 1250000
variable {K : Type} [Field K] [NumberField K] {Q : DigitPrime K} {P : ScaleParams}
variable {G : ColdPrice K} {J : ColdPrice (ZMod Q.q)} {C : ℕ} {E T : ℝ}
open OrbArithmetic.Windows OrbArithmetic.Points
attribute [local instance] Mask.law LocalData.envelope Sensors.law Gain.law readKnowledge
variable {q d : ℕ} {s : Scale q P} {x : ℝ}

theorem remove_fee {m b τ : ℝ}
    (h : ∀ t : ℝ, 1 ≤ t →
      x ≤ 1/m + 1/b^39 + 3/2*exp (-τ) + 5*exp (-t) + 1/50*exp (-t)) :
    x ≤ 1/m + 1/b^39 + 3/2*exp (-τ) := by
  have ev := (eventually_ge_atTop (1:ℝ)).mono h
  have lim := tendsto_exp_neg_atTop_nhds_zero
  have bound := ge_of_tendsto
    ((tendsto_const_nhds.add (lim.const_mul 5)).add (lim.const_mul (1/50))) ev
  simpa using bound

def tariff {q : ℕ} {P : ScaleParams} (s : Scale q P) (d : ℕ) (E : ℝ) :=
  1/(s.m:ℝ) + 1/(s.b:ℝ)^39 + 3/2 * exp (-slack s d E)

theorem residual (hd : 0 < d) (he : 0 ≤ E) (s : Scale q P) :
    tariff s d E ≤ (3/2 + 2/(s.b:ℝ)^37)*exp (-slack s d E) := by
  have bp : (0:ℝ) < s.b := by exact_mod_cast s.b_pos
  have hb : (1:ℝ) ≤ s.b := by exact_mod_cast s.b_pos
  have hm : (s.b:ℝ)^39 ≤ s.m := by
    rw [s.m_eq,Nat.cast_pow]
    exact pow_le_pow_right₀ hb (by have := P.J_large; omega)
  have hv : 1/(s.m:ℝ) ≤ 1/(s.b:ℝ)^39 :=
    one_div_le_one_div_of_le (by positivity) hm
  have h : 1/(s.b:ℝ)^2 ≤ exp (-slack s d E) := by
    rw [exp_neg,← one_div (exp _)]
    apply one_div_le_one_div_of_le (exp_pos _)
    rw [← le_log_iff_exp_le (by positivity),log_pow]
    norm_num
    exact slack_le hd he
  have scale : 2/(s.b:ℝ)^37*(1/(s.b:ℝ)^2) = 2/(s.b:ℝ)^39 := by
    field_simp
  have hc := mul_le_mul_of_nonneg_left h (show (0:ℝ) ≤ 2/(s.b:ℝ)^37 by positivity)
  rw [scale,show 2/(s.b:ℝ)^39 = 1/(s.b:ℝ)^39 + 1/(s.b:ℝ)^39 by ring] at hc
  unfold tariff
  rw [add_mul]
  linarith only [hv,hc]

theorem by_length (s : Scale q P) (d : ℕ) (E : ℝ) :
    exp (-slack s d E) ≤ exp (E + 4*d + 13) * (s.m:ℝ)^(-(P.c^2/d)) := by
  have b := div_le_div_of_nonneg_right (length_lower s) (Nat.cast_nonneg d : (0:ℝ) ≤ _)
  rw [mul_div_right_comm] at b
  rw [Real.rpow_def_of_pos (by exact_mod_cast s.m_pos : 0 < (s.m:ℝ)),← exp_add]
  apply exp_le_exp.mpr
  unfold slack
  linarith only [b]

variable [IsGalois ℚ K]

/-- Uniform in the overhead E. The threshold can be as low as the
measured demand. Here the standard excess supplies b, which suffices. -/
theorem measured (Q : DigitPrime K) (P : ScaleParams) (C : ℕ) :
    ∀ᶠ s in Scale.large Q.q P, ∀ g : Gal(K/ℚ), s.Excess g →
      ∀ {A : Type} [Field A] [IsAlgClosed A] (H : ColdPrice A) (i : K →+* A),
        H.ProductFormulaAt i →
        ∀ (J : ColdPrice (ZMod Q.q)), IsReduction (H.global i) Q.res J →
        ∀ {L : Type} [Finite L] [Nonempty L] {ι : Type} [Fintype ι] {n : ℕ} [NeZero n]
          {V : View Plane L} {a : ι → Low Q L} {y : Fin n → L → 𝓞 K},
          Admissible Q s C V a y → ∀ E : ℝ, 0 ≤ E →
          0 ≤ slack s (Module.finrank ℚ K) E →
          (∀ j l, WidthLE (y j l) (s.m * Q.c + E)) →
          gain (H.restrict i) J V a y ≤ tariff s (Module.finrank ℚ K) E := by
  have hd : 0 < Module.finrank ℚ K := Module.finrank_pos
  filter_upwards [ready Q P (C+1), demand_fits Q.q P hd (C+1)] with s ok fits
  intro g high A _ _ H i hPF J hred L _ _ ι _ n _ V a y adm E he hs narrow
  unfold tariff
  apply remove_fee
  intro t ht
  obtain ⟨w⟩ := analytic_area Q (j := 1) ok g he hs
    ((area_debit ok.tall hd he hs).trans fits)
    (by rw [slack_exact s hd]; exact band_volume high) H i hPF adm narrow t ht
  have ub := w.joint hred (fun l j => y j l) (fun _ _ h => funext h)
  rw [priceBound,pow_one] at ub
  exact ub

/-- An explicit finite error, with the endpoint exponent and fixed width offset. -/
theorem endpoint (Q : DigitPrime K) (P : ScaleParams) (C : ℕ) (E : ℝ) (he : 0 ≤ E) :
    ∀ᶠ s in Scale.large Q.q P, ∀ g : Gal(K/ℚ), s.Excess g →
      ∀ {A : Type} [Field A] [IsAlgClosed A] (H : ColdPrice A) (i : K →+* A),
        H.ProductFormulaAt i →
        ∀ (J : ColdPrice (ZMod Q.q)), IsReduction (H.global i) Q.res J →
        ∀ {L : Type} [Finite L] [Nonempty L] {ι : Type} [Fintype ι] {n : ℕ} [NeZero n]
          {V : View Plane L} {a : ι → Low Q L} {y : Fin n → L → 𝓞 K},
          Admissible Q s C V a y →
          (∀ j l, WidthLE (y j l) (s.m * Q.c + E)) →
          gain (H.restrict i) J V a y ≤
            (3/2 + 2/(s.b:ℝ)^37) * exp (E + 4*(Module.finrank ℚ K:ℝ) + 13) *
              (s.m:ℝ)^(-(P.c^2/Module.finrank ℚ K)) := by
  let d := Module.finrank ℚ K
  have hd : 0 < d := Module.finrank_pos
  have hc := P.c_pos
  have hpos : 0 < P.c^2/(d:ℝ) := by positivity
  have m : Tendsto (fun s : Scale Q.q P => (s.m : ℝ)) (Scale.large Q.q P) atTop :=
    Scale.tendsto_m_real
  have late := (tendsto_log_atTop.comp m).eventually
    (eventually_ge_atTop ((E + 4*d + 13)/(P.c^2/d)))
  filter_upwards [measured Q P C, late] with s ub size
  intro g high A _ _ H i hPF J hred L _ _ ι _ n _ V a y adm narrow
  have bound := (div_le_iff₀ hpos).mp (show (E + 4*d + 13)/(P.c^2/d) ≤ log s.m from size)
  have len := div_le_div_of_nonneg_right (length_lower s) (Nat.cast_nonneg d : (0:ℝ) ≤ _)
  rw [mul_div_right_comm] at len
  have hs : 0 ≤ slack s d E := by unfold slack; linarith only [bound,len]
  refine (ub g high H i hPF J hred adm E he hs narrow).trans ((residual hd he s).trans ?_)
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (by_length s d E) (by positivity)


end PrimeOrb.Compare30
end
namespace Orb30.TurnEstimate
open Filter Real

/-- Numerical part of the varying allowance. β=c²/d and B=4d+13.
The first conclusion gives the nonnegative-slack condition from the
regular length lower bound. The second absorbs the full endpoint price. -/
theorem ordinary {C α β B : ℝ} (hα : 0 < α) (hβ : α < β) :
    ∀ᶠ M : ℝ in atTop, ∀ b : ℝ, 1 ≤ b →
      C * √(log M) + B ≤ β * log M ∧
      (3/2 + 2/b^37) * exp (C * √(log M) + B) * M^(-β) ≤ M^(-α) := by
  let δ := β - α
  have hd : 0 < δ := sub_pos.mpr hβ
  filter_upwards [eventually_ge_atTop (1:ℝ),tendsto_log_atTop.eventually
    (eventually_ge_atTop ((C^2/δ + 2*B + 6)/δ))] with M hM hl
  intro b hb
  have h0 : 0 < M := by linarith
  have hL := log_nonneg hM
  have h1 : C^2/δ + 2*B + 6 ≤ log M * δ := (div_le_iff₀ hd).mp hl
  have h2 : 2*C*√(log M) ≤ δ*log M + C^2/δ := by
    rw [add_comm (δ*log M),← sub_le_iff_le_add,le_div_iff₀ hd]
    nlinarith only [sq_nonneg (δ * √(log M) - C),
      congrArg (fun t => δ^2*t) (sq_sqrt hL)]
  have h3 : C * √(log M) + B + 3 ≤ (β-α)*log M := by
    change _ ≤ δ*log M
    linarith
  constructor
  · nlinarith
  have hu : 3/2 + 2/b^37 ≤ exp 3 := by
    have h4 : 1 ≤ b^37 := one_le_pow₀ hb
    have h5 : 2/b^37 ≤ 2 := by rw [div_le_iff₀ (by linarith : 0 < b^37)];linarith
    linarith [Real.add_one_le_exp (3:ℝ)]
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hu (exp_pos _).le)
    (Real.rpow_nonneg h0.le _)).trans ?_
  rw [rpow_def_of_pos h0,rpow_def_of_pos h0,← exp_add,← exp_add,exp_le_exp]
  linarith

#print axioms ordinary
end Orb30.TurnEstimate

noncomputable section
namespace PrimeOrb.Compare30
open Filter Real NumberField FieldTarget OrbArithmetic
open OAI.NumberTheory.Transcendence.Tensor
open OAI.NumberTheory.ExtendedRiemannHypothesis
open Primes Activation Activation.High Activation.Extraction Activation.LowSensors
open scoped Topology Classical
set_option linter.concreteInstances false
set_option maxRecDepth 6000
set_option maxHeartbeats 1250000
variable {K : Type} [Field K] [NumberField K] {Q : DigitPrime K} {P : ScaleParams}
variable {G : ColdPrice K} {J : ColdPrice (ZMod Q.q)} {C : ℕ} {E T : ℝ}
open OrbArithmetic.Windows OrbArithmetic.Points
attribute [local instance] Mask.law LocalData.envelope Sensors.law Gain.law readKnowledge
variable {q d : ℕ} {s : Scale q P} {x : ℝ}

variable [IsGalois ℚ K]
theorem varying30 (Q : DigitPrime K) (P : ScaleParams) (C : ℕ) {A₀ α : ℝ}
    (hA : 0 ≤ A₀) (hα : 0 < α) (hβ : α < P.c^2/(Module.finrank ℚ K:ℝ)) :
    ∀ᶠ s in Scale.large Q.q P, ∀ g : Gal(K/ℚ), s.Excess g →
      ∀ {A : Type} [Field A] [IsAlgClosed A] (H : ColdPrice A) (i : K →+* A),
        H.ProductFormulaAt i →
        ∀ (J : ColdPrice (ZMod Q.q)), IsReduction (H.global i) Q.res J →
        ∀ {L : Type} [Finite L] [Nonempty L] {ι : Type} [Fintype ι] {n : ℕ} [NeZero n]
          {V : View Plane L} {a : ι → Low Q L} {y : Fin n → L → 𝓞 K},
          Admissible Q s C V a y →
          (∀ j l, WidthLE (y j l) (s.m * Q.c + A₀ * √(log s.m))) →
          gain (H.restrict i) J V a y ≤
            (s.m:ℝ)^(-α) := by
  let d := Module.finrank ℚ K
  have hd : 0 < d := Module.finrank_pos
  have m : Tendsto (fun s : Scale Q.q P => (s.m : ℝ)) (Scale.large Q.q P) atTop :=
    Scale.tendsto_m_real
  have late := m.eventually (Orb30.TurnEstimate.ordinary (C:=A₀) (B:=4*d+13) hα hβ)
  filter_upwards [measured Q P C, late] with s ub size
  intro g high A _ _ H i hPF J hred L _ _ ι _ n _ V a y adm narrow
  have hb : (1:ℝ) ≤ s.b := by exact_mod_cast s.b_pos
  obtain ⟨bound,finish⟩ := size s.b hb
  have len := div_le_div_of_nonneg_right (length_lower s) (Nat.cast_nonneg d : (0:ℝ) ≤ _)
  rw [mul_div_right_comm] at len
  let F := A₀ * √(log s.m)
  have he : 0 ≤ F := mul_nonneg hA (sqrt_nonneg _)
  have hs : 0 ≤ slack s d F := by
    unfold slack F d
    unfold d at len bound
    linarith only [bound,len]
  refine (ub g high H i hPF J hred adm F he hs narrow).trans ((residual hd he s).trans ?_)
  rw [← add_assoc (A₀ * √(log s.m))] at finish
  refine le_trans ?_ finish
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (by_length s d F) (by positivity)

#print axioms endpoint
#print axioms varying30
end PrimeOrb.Compare30
end
namespace Orb30.Debit
open MeasureTheory Real

/-- The negative-part transfer charges the lost part of the parity
superlevel set. The conclusion includes equality at the certificate threshold. -/
theorem certificate {Y : Set ℝ} {R T : ℝ → ℝ} {η M b F Q L W : ℝ}
    (he : 0 < η) (hm : 0 < M) (hb : 0 < b)
    (hY : volume Y ≠ ⊤)
    (ha : MeasurableSet {y ∈ Y | Q + (6*F + η)/M ≤ R y})
    (hc : MeasurableSet {y ∈ Y | Q + 6*F/M ≤ T y})
    (hi : IntegrableOn (fun y => max (R y-T y) 0) Y)
    (htr : (∫ y in Y, max (R y-T y) 0) ≤ 2/(M*b^49)*W)
    (hsize : 4*L + 2/(η*b^49)*W ≤ volume.real {y ∈ Y | Q + (6*F + η)/M ≤ R y}) :
    ENNReal.ofReal (4*L) ≤ volume {y ∈ Y | Q + 6*F/M ≤ T y} := by
  let A := {y ∈ Y | Q + (6*F + η)/M ≤ R y}
  let B := {y ∈ Y | Q + 6*F/M ≤ T y}
  have haY : A ⊆ Y := fun _ h => h.1
  have hbY : B ⊆ Y := fun _ h => h.1
  have hs : A \ B ⊆ Y := fun _ h => h.1.1
  have hfin : volume (A \ B) ≠ ⊤ := ne_top_of_le_ne_top hY (measure_mono hs)
  have h1 : volume.real (A \ B) * (η/M) ≤ 2/(M*b^49)*W := by
    rw [← smul_eq_mul,← setIntegral_const]
    refine le_trans ?_ ((setIntegral_mono_set hi (Filter.Eventually.of_forall
      (fun y => le_max_right _ _)) (Filter.Eventually.of_forall (fun _ h => hs h))).trans htr)
    apply setIntegral_mono_on (integrableOn_const hfin) (hi.mono_set hs) (ha.diff hc)
    intro y hy
    have ht : T y < Q+6*F/M := lt_of_not_ge (fun h => hy.2 ⟨hy.1.1,h⟩)
    have hr := hy.1.2
    rw [add_div] at hr
    exact le_trans (by linarith : η/M ≤ R y-T y) (le_max_left _ _)
  have h2 : volume.real (A \ B) ≤ 2/(η*b^49)*W := by
    apply le_of_mul_le_mul_right _ (div_pos he hm)
    exact h1.trans_eq (by field_simp)
  have hf := ne_top_of_le_ne_top hY (measure_mono haY)
  have hg := ne_top_of_le_ne_top hY (measure_mono hbY)
  have hu := measureReal_sdiff_add_inter hc hf
  have hv : volume.real (A ∩ B) ≤ volume.real B := measureReal_mono Set.inter_subset_right hg
  change _ ≤ volume.real A at hsize
  change volume.real (A \ B) + volume.real (A ∩ B) = volume.real A at hu
  exact (ENNReal.ofReal_le_ofReal (by linarith : 4*L ≤ volume.real B)).trans
    (le_of_eq (ENNReal.ofReal_toReal hg))

#print axioms certificate

/-- Strict debit as contrapositive, retaining the threshold sign. -/
theorem debit {Y : Set ℝ} {R T : ℝ → ℝ} {η M b F Q L W : ℝ}
    (he : 0 < η) (hm : 0 < M) (hb : 0 < b)
    (hY : volume Y ≠ ⊤)
    (ha : MeasurableSet {y ∈ Y | Q + (6*F + η)/M ≤ R y})
    (hc : MeasurableSet {y ∈ Y | Q + 6*F/M ≤ T y})
    (hi : IntegrableOn (fun y => max (R y-T y) 0) Y)
    (htr : (∫ y in Y, max (R y-T y) 0) ≤ 2/(M*b^49)*W)
    (hs : volume {y ∈ Y | Q + 6*F/M ≤ T y} < ENNReal.ofReal (4*L)) :
    1/2 * η * b^49 * (volume.real {y ∈ Y | Q + (6*F+η)/M ≤ R y}-4*L) < W := by
  have h := lt_of_not_ge (fun hsize => hs.not_ge (certificate he hm hb hY ha hc hi htr hsize))
  have e := mul_lt_mul_of_pos_left h (show 0 < η * b^49 by positivity)
  rw [mul_add,← mul_assoc (η*b^49) (2/(η*b^49)),show (η*b^49) * (2/(η*b^49)) = 2 by field_simp] at e
  linarith

#print axioms debit
end Orb30.Debit

noncomputable section
namespace PrimeOrb.Paper
open Filter Real Finset NumberField MeasureTheory FieldTarget FieldTarget.PrimePairs
open AggregateReceiver PrimeHorn SuperZetaResearch.Discriminant23SplitMass
open SuperZetaResearch.LiuComparison DyadicPrimeWindow
open OAI.NumberTheory.Transcendence.Tensor
open OAI.NumberTheory.ExtendedRiemannHypothesis Primes
open Activation Activation.High Activation.Extraction Activation.LowSensors
open OrbArithmetic OrbArithmetic.Points OrbArithmetic.Windows OrbArithmetic.Common
open FieldTarget.WordTrial
open scoped Topology Classical
set_option maxHeartbeats 2500000
set_option maxRecDepth 7600
set_option linter.concreteInstances false
local notation "K₀" => Discriminant23GaloisField
variable {q : ℕ} {P : ScaleParams}
attribute [local instance] Mask.law LocalData.envelope Sensors.law Gain.law readKnowledge


open DigitSum
theorem certificate30 {Q : DigitPrime K₀} (hq : 1000000 ≤ Q.q)
    {s : Scale Q.q P} {C j : ℕ} (ok : Ready Q (C+j) s)
    {E τ F : ℝ} (he : 0 ≤ E) (ht : 0 ≤ τ)
    (hf : offset 6 E τ + 2*depth (C+j) s.m ≤ F)

    {A : Type} [Field A] [IsAlgClosed A] (H : ColdPrice A) (i : K₀ →+* A)
    (hPF : H.ProductFormulaAt i) (J : ColdPrice (ZMod Q.q)) (hred : IsReduction (H.global i) Q.res J)
    {L ι : Type} [Finite L] [Nonempty L] [Fintype ι] {n : ℕ} [NeZero n]
    {V : View Plane L} {lows : ι → Low Q L} {y : Fin n → L → 𝓞 K₀}
    (adm : Admissible Q s C V lows y)
    (narrow : ∀ a l, WidthLE (y a l) (s.m * Q.c + E))
    {β : Type} (f : L → β) (det : ∀ l l', (∀ a, y a l = y a l') → f l = f l')
    (R : ℝ → ℝ) {η W : ℝ} (hη : 0 < η)
    (hY : volume {y : ℝ | exp y ∈ s.H.carrier} ≠ ⊤)
    (ha : MeasurableSet {y : ℝ | exp y ∈ s.H.carrier ∧
      log Q.q + (6*F+η)/(s.m:ℝ) ≤ R y})
    (hc : MeasurableSet (badLogs s F))
    (hi : IntegrableOn (fun y => max (R y - turnMass s (exp y)) 0)
      {y : ℝ | exp y ∈ s.H.carrier})
    (htr : (∫ y in {y : ℝ | exp y ∈ s.H.carrier}, max (R y - turnMass s (exp y)) 0)
      ≤ 2/((s.m:ℝ)*(s.b:ℝ)^49)*W) :
    let size := volume.real {y : ℝ | exp y ∈ s.H.carrier ∧
      log Q.q + (6*F+η)/(s.m:ℝ) ≤ R y}
    (4 * lengthNeeded 6 E τ + 2/(η*(s.b:ℝ)^49)*W ≤ size →
    J.center (V.withLows lows ⊔ View.copy finalSite f) ≤
      (H.restrict i).center V + charge lows +
      (n:ℝ) * (1/(s.m:ℝ)^j + 1/(s.b:ℝ)^39 + 3/2 * exp (-τ))) ∧
    (1/(s.m:ℝ)^j + 1/(s.b:ℝ)^39 + 3/2 * exp (-τ) <
       jointGain (H.restrict i) J V lows n f →
     1/2 * η * (s.b:ℝ)^49 * (size - 4*lengthNeeded 6 E τ) < W) := by
  have hm : 0 < (s.m:ℝ) := by exact_mod_cast s.m_pos
  have hb : 0 < (s.b:ℝ) := by exact_mod_cast s.b_pos
  constructor
  · intro hs
    exact price30 hq ok he ht hf (Orb30.Debit.certificate (T:=fun y => turnMass s (exp y)) (R:=R) (Y:={y : ℝ | exp y ∈ s.H.carrier}) (W:=W)
      (Q:=log Q.q) (F:=F) (L:=lengthNeeded 6 E τ) hη hm hb hY ha hc hi htr hs)
      H i hPF J hred adm narrow f det
  intro gain
  apply Orb30.Debit.debit (T:=fun y => turnMass s (exp y)) (R:=R) (Y:={y : ℝ | exp y ∈ s.H.carrier}) (W:=W) (Q:=log Q.q) (F:=F)
    (L:=lengthNeeded 6 E τ) hη hm hb hY ha hc hi htr
  apply lt_of_not_ge
  intro high
  change ENNReal.ofReal (4 * lengthNeeded 6 E τ) ≤ volume (badLogs s F) at high
  rw [← volumeSpikes_eq] at high
  exact gain.not_ge (volumeGain hq ok he ht hf high H i hPF J hred adm narrow f det)

#print axioms certificate30
end PrimeOrb.Paper
end

