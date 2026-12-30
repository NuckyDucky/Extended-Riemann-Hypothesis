import ArcCenter

/-! ## Seed from separated log points and grow from there -/
noncomputable section
namespace OrbArithmetic.Points
open Filter Real NumberField FieldTarget
open OAI.NumberTheory.Transcendence.Tensor
open OAI.NumberTheory.ExtendedRiemannHypothesis
open Primes Activation Activation.High Activation.Extraction Activation.LowSensors
open OrbArithmetic.Windows
open scoped Topology Classical
set_option linter.concreteInstances false
set_option maxRecDepth 6000
set_option maxHeartbeats 950000
open OAI.NumberTheory.Transcendence.Arith
variable {K L A : Type} [Field K] [NumberField K] [Field A] [IsAlgClosed A]
  {n q d : ℕ} {P : ScaleParams} {s : Scale q P}
  {H : ColdPrice A} {i : K →+* A} {V : View Plane L} {S T : Sensors (𝓞 K) L}
  {z : Fin n → L → 𝓞 K} {B : Band} {a b h τ : ℝ}

open AxisGrowth (Base)
open private hi hi_pos m_ge small core_gap from
  OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.High.Seed

variable {E : ℝ}
variable [Finite L] [Nonempty L] [NeZero n] [Sensors.Law] [Gain.Law]
  {g : Gal(K/ℚ)} {C : ℝ}

def number (r : Radius) (d : ℕ) (E τ : ℝ) :=
  (E+ask d 0 τ+2)*d/r.inner

omit [Sensors.Law] [Gain.Law] in
lemma number_pos (r : Radius) (hd : 0 < d) (he : 0 ≤ E) (ht : 0 ≤ τ) :
    0 < number r d E τ := by
  unfold number ask
  have := r.inner_pos
  positivity

variable {r : Radius}

theorem point_supply (heat : Gain.Thermal) (hPF : H.ProductFormulaAt i) (hd : 0 < d) (hτ : 0 ≤ τ)
    (ha : Base s d (primeWeight g)) (den : Density d (primeWeight (1 : Gal(K/ℚ))))
    (hh : 0 ≤ height s d C) (width : ∀ j l, WidthLE (z j l) (height s d C))
    (ch : S.Charged V (H.global i) (n * budget s))
    (eligible : ∀ l, Tube r.outer s g V S (z l)) (he : 0 ≤ E)
    (heq : C*√(log s.m) = E)
    (hot : Packed r s d (primeWeight g) (E+reserve (number r d E τ) τ) (number r d E τ))
    (target : ℝ) :
    ∃ (U : Sensors (𝓞 K) L) (D : Band) (j : ℕ), Preserves S U ∧ Backs U z D j ∧
      target < D.logLength / d ∧
      U.bar V (H.global i) ≤ S.bar V (H.global i) +
        (1 / (s.b:ℝ)^39 + 3/2*exp (-τ))*n := by
  have hN := number_pos r hd he hτ
  let N := number r d E τ
  obtain ⟨Z',hn,hhot,apart⟩ := hot
  obtain ⟨Z,hsub,hZ⟩ := Finset.exists_subset_card_eq (Nat.ceil_le.mpr hn)
  have hz := fun v hv => hhot v (hsub hv)
  let hist := [blockOf Z]
  let cap := log (hi s) + r.outer
  have hp : Pool r cap .first hist Z := by
    refine ⟨fun _ h _ hy => apart _ (hsub h) _ (hsub hy), ?_, ?_⟩
    · intro v hv
      exact add_le_add ((le_log_iff_exp_le (hi_pos s)).mpr (hz v hv).1)
        (by unfold Radius.inner; linarith only [r.outer_pos])
    · intro v hv
      unfold hist
      rw [List.flatten_singleton]
      exact List.mem_map_of_mem (Finset.mem_toList.mpr hv)
  have hcap : exp cap < 1/s.b := by
    calc
      _ ≤ (Batch.mk .first (log (hi s))).scale * 2 :=
        (Batch.mk .first (log (hi s))).right_le r
      _ = hi s * 2 := by rw [Batch.scale,exp_log (hi_pos s)]
      _ ≤ hi s * s.m := mul_le_mul_of_nonneg_left (m_ge s) (hi_pos s).le
      _ < _ := small s
  have hcard : N ≤ (Z.card:ℝ) := by rw [hZ]; exact Nat.le_ceil _
  let F := install (shape r) z S hist
  obtain ⟨B,hB,below,back⟩ := pool_backs hp S z
  have len : C * √(log s.m) + ask d 0 τ + 2 ≤ B.logLength / d := by
    rw [heq,hB,le_div_iff₀ (by exact_mod_cast hd : (0:ℝ)<d),mul_comm r.inner]
    exact (div_le_iff₀ r.inner_pos).mp hcard
  have keeps : Preserves S F := fun _ _ => install_has_old _ _ _
  obtain ⟨U,D,j,hk,hb,hl,hc⟩ := extend_any hPF hd hτ ha den hh width
    (fun l => tube_eligible r.outer_pos (eligible l)) keeps back
    (fun x hx => (below x hx).trans_lt hcap) len target
  refine ⟨U,D,j,hk,hb,hl,?_⟩
  have seed := center_cost heat hPF hh width ch eligible hz hZ hN.le hτ heq
  change F.bar V (H.global i) ≤ _ at seed
  linarith only [seed,hc]

#print axioms point_supply
end OrbArithmetic.Points
