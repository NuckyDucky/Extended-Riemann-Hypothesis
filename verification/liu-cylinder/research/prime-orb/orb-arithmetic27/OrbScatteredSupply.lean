import OrbScattered

/-! ## A fixed number of hot prime windows suffices at any spacing -/
noncomputable section
namespace OrbArithmetic.Windows
open Filter Real Topology NumberField FieldTarget
open OAI.NumberTheory.Transcendence.Tensor OAI.NumberTheory.Transcendence.Arith
open OAI.NumberTheory.ExtendedRiemannHypothesis
open Primes Activation Activation.High
set_option linter.concreteInstances false
set_option maxRecDepth 5000
set_option maxHeartbeats 950000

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
theorem scattered_supply (heat : Gain.Thermal) (hPF : H.ProductFormulaAt i) (hd : 0 < d) (hτ : 0 ≤ τ)
    (ha : Base s d (primeWeight g)) (den : Density d (primeWeight (1 : Gal(K/ℚ))))
    (hh : 0 ≤ height s d C) (width : ∀ j l, WidthLE (z j l) (height s d C))
    (ch : S.Charged V (H.global i) (n * budget s))
    (eligible : ∀ l, Eligible s g V S (z l)) (he : 0 ≤ E)
    (heq : C*√(log s.m) = E)
    (hot : Scattered s d (primeWeight g) (E+reserve (need P d E τ) τ) (need P d E τ))
    (target : ℝ) :
    ∃ (U : Sensors (𝓞 K) L) (D : Band) (j : ℕ), Preserves S U ∧ Backs U z D j ∧
      target < D.logLength / d ∧
      U.bar V (H.global i) ≤ S.bar V (H.global i) +
        (1 / (s.b:ℝ)^39 + 3/2*exp (-τ))*n := by
  have hN := need_pos P hd he hτ
  let N := need P d E τ
  obtain ⟨Z',hn,hhot,apart⟩ := hot
  obtain ⟨Z,hsub,hZ⟩ := Finset.exists_subset_card_eq (Nat.ceil_le.mpr hn)
  have hz := fun v hv => hhot v (hsub hv)
  let hist := [blockOf Z]
  let cap := log (hi s)
  have hp : Pool (radius P) cap .first hist Z := by
    refine ⟨fun _ h _ hy => apart _ (hsub h) _ (hsub hy), ?_, ?_⟩
    · intro v hv
      rw [show cap = log (hi s) from rfl,le_log_iff_exp_le (hi_pos s)]
      refine (hz v hv _ (Batch.mem_window.mpr ⟨exp_pos _,?_⟩)).1
      rw [log_exp,add_sub_cancel_left,abs_of_pos (radius P).inner_pos]
      exact core_gap
    · intro v hv
      unfold hist
      rw [List.flatten_singleton]
      exact List.mem_map_of_mem (Finset.mem_toList.mpr hv)
  have hcap : exp cap < 1/s.b := by
    unfold cap
    rw [exp_log (hi_pos s)]
    exact lt_of_le_of_lt
      (le_mul_of_one_le_right (hi_pos s).le (one_le_two.trans (m_ge s))) (small s)
  have hcard : N ≤ (Z.card:ℝ) := by rw [hZ]; exact Nat.le_ceil _
  let F := install (shape (radius P)) z S hist
  obtain ⟨B,hB,below,back⟩ := pool_backs hp S z
  have len : C * √(log s.m) + ask d 0 τ + 2 ≤ B.logLength / d := by
    rw [heq,hB,le_div_iff₀ (by exact_mod_cast hd : (0:ℝ)<d),mul_comm (radius P).inner]
    exact (div_le_iff₀ (radius P).inner_pos).mp hcard
  have keeps : Preserves S F := fun _ _ => install_has_old _ _ _
  obtain ⟨U,D,j,hk,hb,hl,hc⟩ := extend_any hPF hd hτ ha den hh width eligible keeps back
    (fun x hx => (below x hx).trans_lt hcap) len target
  refine ⟨U,D,j,hk,hb,hl,?_⟩
  have seed := pay_block heat hPF hh width ch eligible hz hZ hN.le hτ heq
  change F.bar V (H.global i) ≤ _ at seed
  linarith only [seed,hc]

#print axioms scattered_supply
end OrbArithmetic.Windows
