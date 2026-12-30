import ArcTube

/-!
## A point with high weight powers a whole small tent

Throughout the new tent select the places at the original center. The
radius is supplied by the tag, not by constancy of the set of primes.
-/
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
open private hi hi_pos small empty primes_empty carrier_empty from
  OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.High.Seed

def HighPoint (s : Scale q P) (d : ℕ) (wa : Nat.Primes → ℝ) (F z : ℝ) : Prop :=
  exp z ≤ s.b / s.X ∧ log q/d + F/s.m ≤ s.core.weight (exp z) wa

def Packed (r : Radius) (s : Scale q P) (d : ℕ) (wa : Nat.Primes → ℝ) (F N : ℝ) : Prop :=
  ∃ Z : Finset ℝ, N ≤ (Z.card:ℝ) ∧
    (∀ z ∈ Z, HighPoint s d wa F z) ∧
    (∀ z ∈ Z, ∀ y ∈ Z, z ≠ y → 2*r.inner ≤ |z-y|)

variable {r : Radius} {g : Gal(K/ℚ)} {C E N : ℝ}

/-- The same D and tags serve the entire interval. No boundary count appears. -/
lemma center_gain {b : Batch} {l : Fin n} {gain : ℝ}
    (hot : HighPoint s d (primeWeight g) (E+gain) b.center)
    (he : Tube r.outer s g V S (z l)) (heq : C*√(log s.m) = E) :
    Gain.Gains S V (z l) (shape r b) (b.left r) (b.right r) (height s d C + gain) := by
  have hm : 0 < (s.m:ℝ) := by exact_mod_cast s.m_pos
  have hw : height s d C + gain ≤ s.m * s.core.weight b.scale (primeWeight g) := by
    rw [height,heq,add_assoc]
    exact (show s.m*(log q/d) + (E+gain) =
      s.m*(log q/d+(E+gain)/s.m) by rw [mul_add,mul_div_cancel₀ _ hm.ne']).le.trans
      (mul_le_mul_of_nonneg_left hot.2 hm.le)
  obtain ⟨D,tag,weight,places⟩ := select_places s.core empty
    (by simp [carrier_empty]) g s.m b.scale
  rw [show empty.weight b.scale (primeWeight (1 : Gal(K/ℚ))) = 0 from
    by simp [Band.weight,primes_empty],add_zero] at weight
  refine ⟨r.outer,r.outer_pos,b.left r / 100,div_pos (b.left_pos r) (by norm_num),?_⟩
  intro x _hx
  refine ⟨D,tag,hw.trans_eq weight.symm,?_⟩
  intro v hv
  rcases places v hv with ⟨htag,hp,hf⟩|⟨_,hp,_⟩
  · have cut : s.m < v.resPrime.val := by
      have h : b.scale * s.m < b.scale * v.resPrime.val :=
        lt_of_le_of_lt (mul_le_mul_of_nonneg_right hot.1 hm.le)
          ((small s).trans_le (s.regL.subset (s.regL.core_subset (s.core.mem_primes.mp hp))).1)
      exact_mod_cast (mul_lt_mul_iff_right₀ b.scale_pos).mp h
    rw [htag]
    refine ⟨cut.le,?_⟩
    apply Bose.VTag.mono (he S (fun _ _ h => h) v hf cut b.scale b.scale_pos
      (s.core.mem_primes.mp hp))
    intro f hf' y hy _
    obtain ⟨hp',hd⟩ := Batch.mem_window.mp (show y 0 ∈ b.window r from hy)
    exact (shape_low_core hy).trans (hf' y hp' (by rwa [b.log_scale]))
  · simp [primes_empty] at hp

variable [Finite L] [Nonempty L] [Sensors.Law]

theorem center_cost (heat : Gain.Thermal) (hPF : H.ProductFormulaAt i)
    (hh : 0 ≤ height s d C) (width : ∀ j l, WidthLE (z j l) (height s d C))
    (ch : S.Charged V (H.global i) (n * budget s))
    (eligible : ∀ l, Tube r.outer s g V S (z l)) {Z : Finset ℝ}
    (hot : ∀ v ∈ Z, HighPoint s d (primeWeight g) (E+reserve N τ) v)
    (count : Z.card = ⌈N⌉₊) (hn : 0 ≤ N) (ht : 0 ≤ τ)
    (heq : C * √(log s.m) = E) :
    (install (shape r) z S [blockOf Z]).bar V (H.global i) ≤
      S.bar V (H.global i) + (1 / (s.b:ℝ)^39 + exp (-τ))*n := by
  let block := blockOf Z
  let T := fresh (shape r) z block
  have hr := reserve_two hn ht
  have hot' (b : Batch) (hb : b ∈ block) :
      HighPoint s d (primeWeight g) (E+reserve N τ) b.center := by
    obtain ⟨v,hv,rfl⟩ := on_block hb
    exact hot v hv
  have mem (k : T.I) : block.get k.1 ∈ block := List.mem_iff_get.mpr ⟨_,rfl⟩
  have hU : 0 ≤ (n:ℝ)*budget s := by unfold budget; positivity
  have cost := Level.variable_peak (T := T) (d := fun j => (block.get j.1).left r)
    (u := fun j => (block.get j.1).right r) (p := fun j => (block.get j.1).scale)
    heat hPF ch hU hh (one_le_two.trans hr) (hi_pos s)
    (fun j => width j.2) (fun j => shape_window r le_rfl)
    (fun j => center_gain (hot' _ (mem j)) (eligible j.2) heq)
    (fun j => (hot' _ (mem j)).1)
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

#print axioms center_gain
#print axioms center_cost
end OrbArithmetic.Points
