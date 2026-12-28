import OrbThinSource
import OrbConclusion

/-!
## The local arithmetic receiver

Keep the low signals' polynomial allowance C fixed. At the step where
the local excess is first spent, use the sharper height b of the carrier.
The last broad interval can still use the original width box.
-/
noncomputable section
namespace OrbArithmetic.Windows
open Filter Real NumberField FieldTarget
open OAI.NumberTheory.Transcendence.Tensor
open OAI.NumberTheory.ExtendedRiemannHypothesis
open Primes Activation Activation.High Activation.Extraction
open private step from OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.High.Bridge
open private tlog from OrbitSchedule
set_option linter.concreteInstances false
set_option maxRecDepth 5000
set_option maxHeartbeats 950000

variable {K : Type} [Field K] [NumberField K] [IsGalois ℚ K]
  {Q : DigitPrime K} {sa : ScaleParams}

attribute [local instance] Mask.law LocalData.envelope Sensors.law Gain.law readKnowledge

theorem assemble_small (Q : DigitPrime K)
    (sa : ScaleParams) (C j : ℕ) {δ : ℝ} :
    ∀ᶠ s in Scale.large Q.q sa, ∀ g : Gal(K/ℚ), ∀ b : ℝ, 0 ≤ b →
    PriceBand s (Module.finrank ℚ K) (primeWeight g⁻¹) (primeWeight (1 : Gal(K/ℚ))) b δ →
    ∀ {A : Type} [Field A] [IsAlgClosed A] (H : ColdPrice A) (i : K →+* A),
    H.ProductFormulaAt i →
    ∀ {L ι : Type} [Finite L] [Nonempty L] [Fintype ι] {n : ℕ} [NeZero n]
      {V : View Plane L} {lows : ι → Low Q L} {y : Fin n → L → 𝓞 K},
      Admissible Q s C V lows y →
      (∀ j l, WidthLE (y j l) (height s (Module.finrank ℚ K) b)) →
      Nonempty (Receiver Q H i V lows y g (height s (Module.finrank ℚ K) C)
        s.m (1/(s.m:ℝ)^j + δ + 5*exp (-(s.m:ℝ)))) := by
  filter_upwards [FieldTarget.OrbitLow.install Transfer.transfer Q sa C j,capacity Q sa C 0]
    with s low cap
  intro g b hb supply A _ _ H i hPF L ι _ _ _ n _ V lows y adm narrow
  obtain ⟨S,paid,ch,cover,cert⟩ := low (H.global i) adm
  let z (j : Fin n) := g • y j
  let h := height s (Module.finrank ℚ K) C
  have hh : 0 ≤ h := (height_range (Q := Q) s C).1
  have hz (j : Fin n) (l : L) : WidthLE (z j l) h :=
    (adm.height j l).map (MulSemiringAction.toRingHom _ _ g)
  have hn : 0 < (n:ℝ) := by exact_mod_cast NeZero.pos n
  have h0 : 0 ≤ height s (Module.finrank ℚ K) b := by
    change 0 ≤ (s.m:ℝ) * Q.c + b * √(log s.m)
    have := Q.c_pos
    positivity
  have hz0 (j : Fin n) (l : L) : WidthLE (z j l) (height s (Module.finrank ℚ K) b) :=
    (narrow j l).map (MulSemiringAction.toRingHom _ _ g)
  obtain ⟨hist,B,len,back,cost⟩ := supply (step hPF h0 hz0 ch (cert g))
  let W := install (shape (radius sa)) z S hist
  change W.bar V (H.global i) / n ≤ S.bar V (H.global i) / n + δ at cost
  rw [div_le_iff₀ hn,add_mul,div_mul_cancel₀ _ hn.ne'] at cost
  have hm : 1 ≤ (s.m:ℝ) := by exact_mod_cast s.m_pos
  let τ : ℝ := s.m
  have full : h + 2*(log (nodes K h) + 2*τ) < B.logLength / Module.finrank ℚ K := by
    rw [len]
    simp only [zero_add,pow_one] at cap
    exact cap
  obtain ⟨T,a,b,ha,hb,hsize,hold,ht,price⟩ :=
    activate hPF V S z hh hz (nodes_one K h) hm back (identity_density K _ _ full)
  refine ⟨⟨T,a,b,ha,hb,hsize,fun j => (cover j).mono hold,ht,hz,?_⟩⟩
  change S.bar V (H.global i) ≤ H.center V + charge lows + n / (s.m:ℝ)^j at paid
  change T.bar V (H.global i) ≤ W.bar V (H.global i) + 5*exp (-τ)*n at price
  rw [show (n:ℝ) / (s.m:ℝ)^j = 1/(s.m:ℝ)^j*n by ring] at paid
  change T.bar V (H.global i) ≤ H.center V + charge lows + (1/(s.m:ℝ)^j + δ + 5*exp (-τ))*n
  linarith only [cost,paid,price]

open FieldTarget.AxisGrowth (Base)
variable {q d : ℕ} {P : ScaleParams}

theorem supply_all (D : ℕ) {E : ℝ} (he : 0 ≤ E)
    (hd : 0 < d) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ s in Scale.large q P, ∀ W : ℝ, 0 ≤ W → ∀ {wa wb : Nat.Primes → ℝ} {C : ℝ},
      Base s d wa → Density d wb →
      C * √(log s.m) ≤ E*tail D s.m →
      Cluster s d wa ((E+2*(W+1))*tail D s.m) (W*tail D s.m) (firstCount P d E*tail D s.m) →
      PriceBand s d wa wb C δ := by
  obtain ⟨ha,hb⟩ := counts P hd he
  have hfee : 0 ≤ 8*(firstCount P d E+1) + 9*(secondCount P d E+1) := by positivity
  filter_upwards [fits_time D, cost_small D _ hfee hδ] with s ht hcost
  intro W hw wa wb C hbase hden hh hot cost step
  obtain ⟨hist,B,hB,hback,hpaid⟩ := grow_local s hd hbase hden he ht.1 ht.2 hw hh hot step
  exact ⟨hist,B,hB,hback,hpaid.trans (add_le_add_right hcost _)⟩

theorem local_receiver (Q : DigitPrime K) (hq : 1000000 ≤ Q.q)
    (sa : ScaleParams) (C D : ℕ) {E ε : ℝ}
    (he : 0 ≤ E) (hε : 0 < ε) :
    ∀ᶠ s in Scale.large Q.q sa, ∀ g : Gal(K/ℚ), ∀ W : ℝ, 0 ≤ W →
      Cluster s (Module.finrank ℚ K) (primeWeight g⁻¹)
        ((E+2*(W+1))*tail D s.m) (W*tail D s.m)
        (firstCount sa (Module.finrank ℚ K) E * tail D s.m) →
    ∀ {A : Type} [Field A] [IsAlgClosed A] (H : ColdPrice A) (i : K →+* A),
    H.ProductFormulaAt i →
    ∀ {L ι : Type} [Finite L] [Nonempty L] [Fintype ι] {n : ℕ} [NeZero n]
      {V : View Plane L} {lows : ι → Low Q L} {y : Fin n → L → 𝓞 K},
      Admissible Q s C V lows y →
      (∀ j l, WidthLE (y j l) (s.m * Q.c + E*tail D s.m)) →
      ∃ B : ℝ, B + 1/50*exp (-(s.m:ℝ)) ≤ ε ∧
        Nonempty (Receiver Q H i V lows y g (height s (Module.finrank ℚ K) C) s.m B) := by
  have hd : 0 < Module.finrank ℚ K := Module.finrank_pos
  filter_upwards [assemble_small Q sa C 1 (δ := ε/3),
    supply_all D he hd (by positivity : 0 < ε/3),
    Scale.tendsto_m_real.eventually (small_error hε),
    tlog.eventually (eventually_gt_atTop 0)] with s hs hp herr hl
  intro g W hw hot A _ _ H i hPF L ι _ _ _ n _ V lows y adm narrow
  let b := E*tail D s.m/√(log s.m)
  have hb : 0 ≤ b := div_nonneg (mul_nonneg he (tail_nonneg ..)) (sqrt_nonneg _)
  have e : b * √(log s.m) = E*tail D s.m := div_mul_cancel₀ _ (sqrt_pos.mpr hl).ne'
  have supply : PriceBand s (Module.finrank ℚ K) (primeWeight g⁻¹)
      (primeWeight (1 : Gal(K/ℚ))) b (ε/3) := hp W hw (core Q hq s g⁻¹) (identity_density K) e.le hot
  have hn : ∀ j l, WidthLE (y j l) (height s (Module.finrank ℚ K) b) := by
    unfold height
    rw [e]
    exact narrow
  have r := hs g b hb supply H i hPF adm hn
  rw [pow_one] at r
  exact ⟨_,herr,r⟩

#print axioms assemble_small
#print axioms local_receiver
end OrbArithmetic.Windows
