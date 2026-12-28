import OrbExtend
import OrbTerminal

/-!
## A bounded initial set of prime windows suffices

For every choice of extra height E and desired price exp(-τ), the required
first count is linear in E and τ. A span W costs 2W of initial surplus.
All later intervals, including the final one, can be chosen afterwards.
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

open AxisGrowth (Base)
open private step from OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.High.Bridge

def need (P : ScaleParams) (d : ℕ) (E τ : ℝ) :=
  (E + ask d 0 τ + 2) * d / (radius P).inner

def reserve (N τ : ℝ) := 1 + τ + log (8*(N+1))

def threshold (P : ScaleParams) (d : ℕ) (E τ W : ℝ) :=
  E + 2*(W + reserve (need P d E τ) τ)

variable {E W : ℝ}

lemma need_pos (P : ScaleParams) (hd : 0 < d) (he : 0 ≤ E) (ht : 0 ≤ τ) :
    0 < need P d E τ := by
  unfold need ask
  have := (radius P).inner_pos
  positivity

lemma reserve_pos {N : ℝ} (hn : 0 ≤ N) (ht : 0 ≤ τ) : 1 ≤ reserve N τ := by
  unfold reserve
  linarith only [ht,log_nonneg (by linarith : 1 ≤ 8*(N+1))]

lemma paid_seed {N : ℝ} (hn : 0 ≤ N) (W τ : ℝ) :
    8 * (⌈N⌉₊:ℝ) * exp (W - 2*(W+reserve N τ)/2) ≤ exp (-τ) := by
  have h1 : 0 < 8*(N+1) := by positivity
  calc
    _ ≤ 8*(N+1)*exp (-τ - log (8*(N+1))) := by
      gcongr 8 * ?_ * exp ?_
      · exact (Nat.ceil_lt_add_one hn).le
      · unfold reserve
        linarith
    _ = exp (-τ) := by rw [exp_sub,exp_log h1,mul_div_cancel₀ _ h1.ne']

variable [Finite L] [Nonempty L] [NeZero n] [Sensors.Law] [Gain.Law]
  {g : Gal(K/ℚ)} {C : ℝ}

/-- A single cluster pays for an arbitrarily long band, at the same scale. -/
theorem strip_supply (hPF : H.ProductFormulaAt i) (hd : 0 < d) (hτ : 0 ≤ τ)
    (ha : Base s d (primeWeight g)) (den : Density d (primeWeight (1 : Gal(K/ℚ))))
    (hh : 0 ≤ height s d C) (width : ∀ j l, WidthLE (z j l) (height s d C))
    (ch : S.Charged V (H.global i) (n * budget s))
    (eligible : ∀ l, Eligible s g V S (z l)) (he : 0 ≤ E) (hw : 0 ≤ W)
    (heq : C*√(log s.m) = E)
    (hot : Cluster s d (primeWeight g) (threshold P d E τ W) W (need P d E τ))
    (target : ℝ) :
    ∃ (U : Sensors (𝓞 K) L) (D : Band) (j : ℕ), Preserves S U ∧ Backs U z D j ∧
      target < D.logLength / d ∧
      U.bar V (H.global i) ≤ S.bar V (H.global i) +
        (1 / (s.b:ℝ)^39 + 3/2*exp (-τ))*n := by
  have hN := need_pos P hd he hτ
  let gain := 2*(W + reserve (need P d E τ) τ)
  have hg : 2 ≤ gain := by unfold gain; linarith only [hw,reserve_pos hN.le hτ]
  have eq : C * √(log s.m) + gain ≤ threshold P d E τ W := by rw [heq]; exact le_rfl
  obtain ⟨cap,hist,Z,hcap,hp,hcard,cost⟩ := seed_local s (step hPF hh width ch eligible) hot hg eq
  let F := install (shape (radius P)) z S hist
  obtain ⟨B,hB,below,back⟩ := pool_backs hp S z
  have len : C * √(log s.m) + ask d 0 τ + 2 ≤ B.logLength / d := by
    rw [heq,hB,le_div_iff₀ (by exact_mod_cast hd : (0:ℝ)<d),mul_comm (radius P).inner]
    exact (div_le_iff₀ (radius P).inner_pos).mp hcard
  have keeps : Preserves S F := fun _ _ => install_has_old _ _ _
  obtain ⟨U,D,j,hk,hb,hl,hc⟩ := extend_any hPF hd hτ ha den hh width eligible keeps back
    (fun x hx => (below x hx).trans_lt hcap) len target
  refine ⟨U,D,j,hk,hb,hl,?_⟩
  have hn : 0 < (n:ℝ) := by exact_mod_cast NeZero.pos n
  change F.bar V (H.global i) / n ≤ S.bar V (H.global i) / n +
    1 / (s.b:ℝ)^39 + 8 * (⌈need P d E τ⌉₊:ℝ) * exp (W-gain/2) at cost
  have seed : F.bar V (H.global i) / n ≤ S.bar V (H.global i) / n +
      1 / (s.b:ℝ)^39 + exp (-τ) := cost.trans (add_le_add le_rfl (paid_seed hN.le W τ))
  rw [div_le_iff₀ hn,add_mul,add_mul,div_mul_cancel₀ _ hn.ne'] at seed
  linarith only [seed,hc]

#print axioms paid_seed
#print axioms strip_supply
end OrbArithmetic.Windows
