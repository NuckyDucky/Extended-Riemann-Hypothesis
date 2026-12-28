import OrbVariablePeak

/-!
## Initial windows can be arbitrarily far apart

A batch at scale x has its own peak x and left cutoff at least x/2.
Thus its contribution to the new price term is at most two per lane.
We use genuine low eligibility, with no earlier high sensor.
-/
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

open private gains from OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.High.Bridge
open private hi hi_pos m_ge small core_gap empty from
  OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.High.Seed

def Scattered (s : Scale q P) (d : ℕ) (wa : Nat.Primes → ℝ) (ex N : ℝ) : Prop :=
  ∃ Z : Finset ℝ, N ≤ (Z.card:ℝ) ∧
    (∀ z ∈ Z, Hot s d wa ex z) ∧
    (∀ z ∈ Z, ∀ y ∈ Z, z ≠ y → 2*(radius P).inner ≤ |z-y|)

lemma reserve_two {N : ℝ} (hn : 0 ≤ N) (ht : 0 ≤ τ) : 2 ≤ reserve N τ := by
  have h1 : 1 ≤ log (8*(N+1)) := (le_log_iff_exp_le (by positivity)).mpr
    (by linarith only [exp_one_lt_three,hn])
  unfold reserve
  linarith only [ht,h1]

lemma seed_cost {N : ℝ} (hn : 0 ≤ N) (τ : ℝ) :
    8 * (⌈N⌉₊:ℝ) * exp (-(reserve N τ-1)) ≤ exp (-τ) := by
  rw [show -(reserve N τ-1) = -τ - log (8*(N+1)) by unfold reserve; ring]
  have h1 : 0 < 8*(N+1) := by positivity
  refine (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (Nat.ceil_lt_add_one hn).le (by norm_num : (0:ℝ) ≤ 8))
    (exp_pos _).le).trans_eq ?_
  rw [exp_sub,exp_log h1,mul_div_cancel₀ _ h1.ne']

omit [NumberField K] in
lemma sum_ratio (r : Radius) (block : Block) (z : Fin n → L → 𝓞 K) :
    ∑ j : (fresh (shape r) z block).I,
      (block.get j.1).scale / (block.get j.1).left r ≤ 2*block.length*n := by
  have card : Fintype.card (fresh (shape r) z block).I = block.length * n := by
    change Fintype.card (Fin block.length × Fin n) = _
    simp
  calc
    _ ≤ ∑ _ : (fresh (shape r) z block).I, (2:ℝ) := by
      apply Finset.sum_le_sum
      intro j _
      rw [div_le_iff₀ (Batch.left_pos ..)]
      linarith only [(block.get j.1).half_scale_le_left r]
    _ = _ := by
      rw [Finset.sum_const,Finset.card_univ,card,nsmul_eq_mul,Nat.cast_mul]
      ring

variable [Finite L] [Nonempty L] [Sensors.Law]
  {g : Gal(K/ℚ)} {E C N : ℝ}

/-- Install a block on the actual old family. The estimate uses the number of sensors. -/
theorem pay_block (heat : Gain.Thermal) (hPF : H.ProductFormulaAt i)
    (hh : 0 ≤ height s d C) (width : ∀ j l, WidthLE (z j l) (height s d C))
    (ch : S.Charged V (H.global i) (n * budget s))
    (eligible : ∀ l, Eligible s g V S (z l)) {Z : Finset ℝ}
    (hot : ∀ v ∈ Z, Hot s d (primeWeight g) (E+reserve N τ) v)
    (count : Z.card = ⌈N⌉₊) (hn : 0 ≤ N) (ht : 0 ≤ τ)
    (heq : C * √(log s.m) = E) :
    (install (shape (radius P)) z S [blockOf Z]).bar V (H.global i) ≤
      S.bar V (H.global i) + (1 / (s.b:ℝ)^39 + exp (-τ))*n := by
  obtain ⟨u,hu⟩ := Z.finite_toSet.bddBelow
  obtain ⟨v,hv⟩ := Z.finite_toSet.bddAbove
  have range : ∀ w ∈ Z, w ∈ Set.Icc u (u+(v-u)) := by
    intro w hw
    rw [add_sub_cancel]
    exact ⟨hu hw,hv hw⟩
  let r := radius P
  let block := blockOf Z
  let T := fresh (shape r) z block
  have hr := reserve_two hn ht
  have sur := local_surplus (wb := primeWeight (1 : Gal(K/ℚ))) s range hot hr
    (C := C) (by rw [heq])
  have mem (k : T.I) : block.get k.1 ∈ block := List.mem_iff_get.mpr ⟨_,rfl⟩
  have hU : 0 ≤ (n:ℝ)*budget s := by unfold budget; positivity
  have cost := Level.variable_peak (T := T) (d := fun j => (block.get j.1).left r)
    (u := fun j => (block.get j.1).right r) (p := fun j => (block.get j.1).scale)
    heat hPF ch hU hh (one_le_two.trans hr) (hi_pos s)
    (fun j => width j.2) (fun j => shape_window r le_rfl)
    (fun j => gains sur (eligible j.2) (mem j))
    (fun j => (sur.bounds _ (mem j)).2.trans (min_le_left ..))
    (fun j => (block.get j.1).scale_pos.le)
  have old : hi s*(n*budget s) = (1/(s.b:ℝ)^39)*n := by
    rw [mul_comm (n:ℝ),← mul_assoc,hi,OrbitSchedule.first_charge]
  have rate := mul_le_mul_of_nonneg_left (sum_ratio r block z)
    (by positivity : 0 ≤ 4*exp (-(reserve N τ-1)))
  have length : block.length = ⌈N⌉₊ := by simp [block,blockOf,count]
  have paid := seed_cost hn τ
  rw [← length] at paid
  change (S ++ T).bar V (H.global i) ≤ _
  linarith only [cost,old,rate,mul_le_mul_of_nonneg_right paid (Nat.cast_nonneg n)]

#print axioms sum_ratio
#print axioms pay_block
end OrbArithmetic.Windows
