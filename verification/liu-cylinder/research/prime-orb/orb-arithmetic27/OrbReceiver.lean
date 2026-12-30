import OrbScale
import OrbitLow
import OAI.NumberTheory.ExtendedRiemannHypothesis.Label.Restriction

/-!
## Actual excess gives a receiver that can be queried after it has been installed

The input character is the inverse of the scale parameter in 'Excess'.
All costs, including pre-existing low reads, are measured at one and the same
global price. The receiver does not use a second finite characteristic.
-/
noncomputable section
namespace OrbArithmetic
open Filter Real NumberField
open OAI.NumberTheory.Transcendence.Tensor
open OAI.NumberTheory.ExtendedRiemannHypothesis
open Primes Activation Activation.High Activation.Extraction
open FieldTarget.AxisGrowth (Base)
open private step from OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.High.Bridge
set_option linter.concreteInstances false

variable {K L A ι : Type} [Field K] [NumberField K] [Field A]
  {Q : DigitPrime K} {sa : ScaleParams} {s : Scale Q.q sa}
  {n : ℕ} [Finite L] [Nonempty L] [Fintype ι]

/-- The same apparatus will serve every per-lane partition. -/
structure Receiver (Q : DigitPrime K) (H : ColdPrice A) (i : K →+* A)
    (V : View Plane L) (lows : ι → Low Q L) (y : Fin n → L → 𝓞 K)
    (g : Gal(K/ℚ)) (h τ budgetPerLane : ℝ) where
  T : Sensors (𝓞 K) L
  a : ℝ
  b : ℝ
  ha : 0 < a
  hb : 0 < b
  size : nodes K h * a ≤ exp (-τ)*b
  low : ∀ j, T.Covers (lows j).x Q.q (lows j).v
  high : ∀ j, T.Has (g • y j) (broad ha hb)
  width : ∀ j l, WidthLE ((g • y j) l) h
  paid : T.bar V (H.global i) ≤ H.center V + charge lows + budgetPerLane*n

/-- The output gain in the same normalization as the historical comparison. -/
def answerGain {β : Type} (H : ColdPrice K) (J : ColdPrice (ZMod Q.q))
    (V : View Plane L) (lows : ι → Low Q L) (out : Fin n → L → β) :=
  (J.center (V.withLows lows ⊔ View.copy finalSite (fun l j => out j l)) -
    H.center V - charge lows) / n

variable [Mask.Law] [Sensors.Law]

theorem Receiver.query [NeZero n] {β : Type} {H : ColdPrice A} {i : K →+* A}
    {V : View Plane L} {lows : ι → Low Q L} {y : Fin n → L → 𝓞 K} {g : Gal(K/ℚ)}
    {h τ B : ℝ} (w : Receiver Q H i V lows y g h τ B)
    {J : ColdPrice (ZMod Q.q)} (hred : IsReduction (H.global i) Q.res J)
    (out : Fin n → L → β) (hf : ∀ j l l', y j l = y j l' → out j l = out j l') :
    answerGain (H.restrict i) J V lows out ≤ B + (1/50)*exp (-τ) := by
  have he := answer_price hred V lows (fun j => g • y j) out
    (fun j l l' e => hf j l l' (by simpa [Pi.smul_apply] using e))
    w.width w.T w.ha w.hb w.low w.high w.size
  rw [answerGain,H.restrict_center,div_le_iff₀ (by exact_mod_cast NeZero.pos n)]
  linarith only [he,w.paid]

variable [Gain.Law]

/-- A history which provides a long band, with total price separated from
the eventual broad read. This interface accepts multiple sources of gain. -/
def Supply (s : Scale Q.q sa) (g : Gal(K/ℚ)) (C k : ℕ) (δ : ℝ) : Prop :=
  ∀ {cost : Hist → ℝ}, Step s (primeWeight g⁻¹) (primeWeight (1 : Gal(K/ℚ)))
    (height s (Module.finrank ℚ K) C) cost →
    ∃ (hist : Hist) (B : Band), B.logLength = (radius sa).inner * (s.m:ℝ)^(k+1+1) ∧
      (∀ t ∈ B.carrier, ∃ b ∈ hist.flatten, t ∈ b.halfCore (radius sa)) ∧
      cost hist ≤ cost [] + δ

/-- Common scale threshold, chosen before the direction, price, admissible
configuration, lane count, output type and requested answers. 'Base' is only a
lower bound on this one core. 'identity' only asks for band density. -/
theorem assemble (tr : Transfer.Theorem) (Q : DigitPrime K)
    (sa : ScaleParams) (C k j : ℕ) {δ : ℝ} :
    ∀ᶠ s in Scale.large Q.q sa,
    ∀ g : Gal(K/ℚ), Supply (Q := Q) s g C k δ →
    Density (Module.finrank ℚ K) (primeWeight (1 : Gal(K/ℚ))) →
    ∀ {A : Type} [Field A] [IsAlgClosed A] (H : ColdPrice A) (i : K →+* A),
    H.ProductFormulaAt i →
    ∀ {L ι : Type} [Finite L] [Nonempty L] [Fintype ι] {n : ℕ} [NeZero n]
      {V : View Plane L} {lows : ι → Low Q L} {y : Fin n → L → 𝓞 K},
      Admissible Q s C V lows y →
      Nonempty (Receiver Q H i V lows y g (height s (Module.finrank ℚ K) C)
        ((s.m:ℝ)^(k+1)) (1/(s.m:ℝ)^j + δ + 5*exp (-((s.m:ℝ)^(k+1))))) := by
  filter_upwards [FieldTarget.OrbitLow.install tr Q sa C j,capacity Q sa C k]
    with s low cap
  intro g supply identity A _ _ H i hPF L ι _ _ _ n _ V lows y adm
  obtain ⟨S,paid,ch,cover,cert⟩ := low (H.global i) adm
  let z (j : Fin n) := g • y j
  let h := height s (Module.finrank ℚ K) C
  have hh : 0 ≤ h := (height_range (Q := Q) s C).1
  have hz (j : Fin n) (l : L) : WidthLE (z j l) h :=
    (adm.height j l).map (MulSemiringAction.toRingHom _ _ g)
  have hn : 0 < (n:ℝ) := by exact_mod_cast NeZero.pos n
  obtain ⟨hist,B,len,back,cost⟩ := supply (step hPF hh hz ch (cert g))
  let W := install (shape (radius sa)) z S hist
  change W.bar V (H.global i) / n ≤ S.bar V (H.global i) / n + δ at cost
  rw [div_le_iff₀ hn,add_mul,div_mul_cancel₀ _ hn.ne'] at cost
  have hm : 1 ≤ (s.m:ℝ) := by exact_mod_cast s.m_pos
  let τ := (s.m:ℝ)^(k+1)
  have full : h + 2*(log (nodes K h) + 2*τ) < B.logLength / Module.finrank ℚ K := by
    rw [len]
    exact cap
  obtain ⟨T,a,b,ha,hb,hsize,hold,ht,price⟩ :=
    activate hPF V S z hh hz (nodes_one K h) (one_le_pow₀ hm (n := k+1)) back (identity _ _ full)
  refine ⟨⟨T,a,b,ha,hb,hsize,fun j => (cover j).mono hold,ht,hz,?_⟩⟩
  change S.bar V (H.global i) ≤ H.center V + charge lows + n / (s.m:ℝ)^j at paid
  change T.bar V (H.global i) ≤ W.bar V (H.global i) + 5*exp (-τ)*n at price
  rw [show (n:ℝ) / (s.m:ℝ)^j = 1/(s.m:ℝ)^j*n by ring] at paid
  change T.bar V (H.global i) ≤ H.center V + charge lows + (1/(s.m:ℝ)^j + δ + 5*exp (-τ))*n
  linarith only [cost,paid,price]

/-- Common scale threshold, chosen before the direction, price, admissible
configuration, lane count, output type and requested answers. 'Base' is only a
lower bound on this one core. 'identity' only asks for band density. -/
theorem from_excess (tr : Transfer.Theorem) (Q : DigitPrime K)
    (sa : ScaleParams) (C k j : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ s in Scale.large Q.q sa,
    ∀ g : Gal(K/ℚ), s.Excess g →
    Base s (Module.finrank ℚ K) (primeWeight g⁻¹) →
    Density (Module.finrank ℚ K) (primeWeight (1 : Gal(K/ℚ))) →
    ∀ {A : Type} [Field A] [IsAlgClosed A] (H : ColdPrice A) (i : K →+* A),
    H.ProductFormulaAt i →
    ∀ {L ι : Type} [Finite L] [Nonempty L] [Fintype ι] {n : ℕ} [NeZero n]
      {V : View Plane L} {lows : ι → Low Q L} {y : Fin n → L → 𝓞 K},
      Admissible Q s C V lows y →
      Nonempty (Receiver Q H i V lows y g (height s (Module.finrank ℚ K) C)
        ((s.m:ℝ)^(k+1)) (1/(s.m:ℝ)^j + δ + 5*exp (-((s.m:ℝ)^(k+1))))) := by
  have hd : 0 < Module.finrank ℚ K := Module.finrank_pos
  filter_upwards [assemble tr Q sa C k j (δ := δ),pool C (k+1) hd hδ]
    with s hs hp
  intro g exc base identity
  exact hs g (fun hstep => hp base identity exc hstep) identity

#print axioms Receiver.query
#print axioms assemble
#print axioms from_excess
end OrbArithmetic
