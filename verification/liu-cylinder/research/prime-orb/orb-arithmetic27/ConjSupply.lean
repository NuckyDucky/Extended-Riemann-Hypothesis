import ConjCost
import ConjStrip
import LayerPartition

/-! ## The usable length counts all backed Frobenius directions -/
noncomputable section
namespace OrbArithmetic.Directions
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
open OrbArithmetic.Points OrbArithmetic.Layers
open OAI.NumberTheory.Transcendence.Arith

open OAI.NumberTheory.Transcendence.Arith
variable {K L A : Type} [Field K] [NumberField K] [IsGalois ℚ K] [Field A] [IsAlgClosed A]
  {n q d : ℕ} {P : ScaleParams} {s : Scale q P}
  {H : ColdPrice A} {i : K →+* A} {V : View Plane L} {S T : Sensors (𝓞 K) L}
  {z : Fin n → L → 𝓞 K} {B : Band} {a b h τ : ℝ}
open AxisGrowth (Base)

variable {E : ℝ}
variable [Finite L] [Nonempty L] [NeZero n] [Sensors.Law] [Mask.Law]
  {g : Gal(K/ℚ)} {n₀ k : ℕ} {C : ℝ} {r : Radius}

theorem supply {D : ℕ} (hk : 0 < k) (heat : Gain.Thermal) (hPF : H.ProductFormulaAt i) (hd : 0 < d) (hτ : 0 ≤ τ)
    (ha : ∀ g : Gal(K/ℚ), Base s d (primeWeight g))
    (den : ∀ g : Gal(K/ℚ), Density d (primeWeight g))
    (hh : 0 ≤ height s d C) (width : ∀ j l, WidthLE (z j l) (height s d C))
    (ch : S.Charged V (H.global i) (n₀ * budget s))
    (active : ∀ l, ∃ u : Gal(K/ℚ), Eligible s u V S (z l) ∧
      ∀ v ∈ s.H.carrier, log q/d + (E+(toll P.c d D+τ))/s.m ≤
        s.core.weight (v/s.X) (primeWeight u))
    (available : ∀ l, ∃ Ω : Finset (Gal(K/ℚ)), Ω.card = k ∧ ∀ u ∈ Ω, ∃ l', u • z l = z l')
    (heq : C*√(log s.m) = E)
    (hD : 2 ≤ D) (sup : Supports P.c d (primeWeight (1 : Gal(K/ℚ))) D)
    (len : required d E τ ≤ k * (s.H.logLength - 1))
    (high : ∀ u ∈ s.H.carrier, log q/d + (E+(toll P.c d D+τ))/s.m ≤
      s.core.weight (u/s.X) (primeWeight g))
    (target : ℝ) :
    ∃ (U : Sensors (𝓞 K) L) (D : Band) (j : ℕ), Preserves S U ∧ Backs U z D j ∧
      target < D.logLength / d ∧
      U.bar V (H.global i) ≤ S.bar V (H.global i) +
        (1 / (s.b:ℝ)^39)*n₀ + (3/2*exp (-τ))*n := by
  let good (a : Gal(K/ℚ)) := ∀ v ∈ s.H.carrier, log q/d + (E+(toll P.c d D+τ))/s.m ≤
    s.core.weight (v/s.X) (primeWeight a)
  have allHot (u : ℝ) (hu : u ∈ s.H.carrier) (a : Gal(K/ℚ)) (hh' : good a) :
      HighPoint s d (primeWeight a) (E+(toll P.c d D+τ)) (log (u/s.X)) := by
    unfold HighPoint
    rw [exp_log (div_pos (s.H.pos_of_mem hu) s.X_pos)]
    exact ⟨div_le_div_of_nonneg_right (s.regH.subset hu).2 s.X_pos.le,hh' u hu⟩
  let P' (t : ℝ) := ∀ a : Gal(K/ℚ), good a →
      HighPoint s d (primeWeight a) (E+(toll P.c d D+τ)) t
  obtain ⟨N,R,runs,sz⟩ := translated (U := P') s allHot
  have works (a : Gal(K/ℚ)) (h : good a) : R.Runs
      (HighPoint s d (primeWeight a) (E+(toll P.c d D+τ))) :=
    fun i t ht => runs i t ht a h
  let B := R.band Finset.univ
  have room : C * √(log s.m) + (ask d 0 τ/2+1) + 2 ≤ k * (B.logLength / d) := by
    rw [heq,← mul_div_assoc,le_div_iff₀ (by exact_mod_cast hd : (0:ℝ)<d)]
    exact len.trans (mul_le_mul_of_nonneg_left (by rw [← sz];exact R.length) (Nat.cast_nonneg _))
  have keeps : Preserves S (S ++ R.panel z) := fun _ _ h => h.inl _
  obtain ⟨U,A',j,hk,hb,hl,hc⟩ := extend heat hk hPF hd hτ ha den hh width
    (fun l => by obtain ⟨a,e,_⟩ := active l;exact ⟨a,e⟩) available keeps (R.backs S z) (fun _ hx => R.deep (works g high) (I := Finset.univ) hx) room target
  refine ⟨U,A',j,hk,hb,hl,?_⟩
  have bill := cost R heat hPF hd hD hτ sup (works g high) hh width ch
    (fun l => by obtain ⟨a,e,h⟩ := active l;exact ⟨a,e,works a h⟩) heq
  linarith only [bill,hc]

#print axioms supply
end OrbArithmetic.Directions
