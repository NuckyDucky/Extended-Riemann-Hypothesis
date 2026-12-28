import WidthIntervals

/-! ## Keep both sides of each interval in the same panel -/
noncomputable section
namespace OrbArithmetic.Width.Intervals
open Filter Real Topology NumberField FieldTarget
open OAI.NumberTheory.Transcendence.Tensor OAI.NumberTheory.Transcendence.Arith
open OAI.NumberTheory.ExtendedRiemannHypothesis
open Primes Activation Activation.High
set_option linter.concreteInstances false
set_option maxRecDepth 5000
set_option maxHeartbeats 950000
open OrbArithmetic.Windows
open scoped Classical
open OrbArithmetic.Points OrbArithmetic.Layers
open Activation.Extraction Activation.LowSensors
open OAI.NumberTheory.Transcendence.Tensor



namespace Family

variable {I : Type} {R : Family I}
  {K L A : Type} [Field K] [NumberField K] [Field A] [IsAlgClosed A]
  {n q d : ℕ} {P : ScaleParams} {s : Scale q P}
  {H : ColdPrice A} {φ : K →+* A} {V : View Plane L} {S : Sensors (𝓞 K) L}
  {z : Fin n → L → 𝓞 K} {g : Gal(K/ℚ)} {C E : ℝ} {r : I → ℝ}

def Hot (R : Family I) (s : Scale q P) (d : ℕ) (g : Gal(K/ℚ)) (E : ℝ) (r : I → ℝ) :=
  ∀ i x, x ∈ Set.Icc (R.l i) (R.l i + R.w i) →
    HighPoint s d (primeWeight g) (E + r i) x

theorem Hot.cap (hot : R.Hot s d g E r) (i : I) : R.right i ≤ s.b / s.X :=
  (hot i _ ⟨(lt_add_of_pos_right _ (R.pos i)).le,le_rfl⟩).1

theorem Hot.raw (hot : R.Hot s d g E r) (i : I) {x : ℝ}
    (hx : x ∈ Set.Icc (R.left i) (R.right i)) :
    x ≤ s.b / s.X ∧ log q/d + (E+r i)/s.m ≤ s.core.weight x (primeWeight g) := by
  have hp : 0 < x := (exp_pos _).trans_le hx.1
  have h := hot i (log x) ⟨(le_log_iff_exp_le hp).mpr hx.1,(log_le_iff_le_exp hp).mpr hx.2⟩
  rwa [HighPoint,exp_log hp] at h

namespace Trim

variable (T : Trim R)

def pair (i : I) : Pair (R.left i) (R.right i) (exp (T.lo i)) (exp (T.hi i)) :=
  Classical.choice (make (exp_pos _) (exp_lt_exp.mpr (T.above i))
    (exp_le_exp.mpr (T.wide i).le) (exp_lt_exp.mpr (T.under i)))

variable [Fintype I]

def panel (z : Fin n → L → 𝓞 K) : Sensors (𝓞 K) L where
  I := (I × Bool) × Fin n
  tent a := (T.pair a.1.1).t a.1.2
  z a := z a.2

omit [NumberField K] in
theorem backs (S : Sensors (𝓞 K) L) (z : Fin n → L → 𝓞 K) :
    Backs (S ++ T.panel z) z T.band 0 := by
  choose η hp hs using fun i => (T.pair i).buffer
  have ev : ∀ᶠ δ in 𝓝[>] (0:ℝ), ∀ i, δ ≤ η i :=
    eventually_all.mpr fun i => (eventually_lt_nhds (hp i)).filter_mono
      nhdsWithin_le_nhds |>.mono (fun _ h => h.le)
  obtain ⟨δ,hd,hw⟩ :=
    ((show ∀ᶠ δ in 𝓝[>] (0:ℝ), 0 < δ from self_mem_nhdsWithin).and ev).exists
  refine ⟨δ,hd,?_⟩
  intro x hx l
  obtain ⟨i,hi⟩ := T.loc hx
  obtain ⟨j,hj⟩ := hs i _ hi
  exact ⟨_,((T.panel z).has ((i,j),l)).inr S,fun y hy near => hj y hy (near.trans (hw i))⟩

open private small from OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.High.Seed
theorem deep (hot : R.Hot s d g E r) {x : ℝ} (hx : x ∈ T.band.carrier) :
    x < 1/s.b := by
  obtain ⟨i,hi⟩ := T.loc hx
  have u := T.band.pos_of_mem hx
  have h : x ≤ (s.b:ℝ)/s.X := ((log_le_iff_le_exp u).mp
    (hi.2.trans (T.under i).le)).trans (hot.cap i)
  have hm : 1 ≤ (s.m:ℝ) := by exact_mod_cast s.m_pos
  exact lt_of_le_of_lt (h.trans (le_mul_of_one_le_right (u.le.trans h)
    hm)) (small s)

end Trim
end Family

#print axioms Family.Hot.raw
#print axioms Family.Trim.backs
#print axioms Family.Trim.deep
end OrbArithmetic.Width.Intervals
