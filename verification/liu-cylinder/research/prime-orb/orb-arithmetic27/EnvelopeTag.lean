import EnvelopeLast

/-! ## Full low values at a bounded depth discharge all low tests

Uses the OpenAI math plane and price API, revision
0a7d702ba75db81ba09de7600adeefcd637588c1, Apache-2.0.
-/
noncomputable section
namespace OrbArithmetic.Envelope
open Filter Real NumberField FieldTarget MeasureTheory
open OAI.NumberTheory.Transcendence.Tensor OAI.NumberTheory.Transcendence.Arith
open OAI.NumberTheory.ExtendedRiemannHypothesis
open Primes Activation Activation.Extraction
open OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror (reflY reflY_zero reflY_one reflY_symm reflY_reflY reflY_eq)
open scoped Classical RealInnerProductSpace Topology
set_option linter.concreteInstances false
set_option maxRecDepth 5000
set_option maxHeartbeats 950000

variable {K : Type} [Field K] [NumberField K] {Q : DigitPrime K} {sa : ScaleParams}
  {s : Scale Q.q sa} {E ι X : Type} {n C : ℕ} {V : View Plane E}
  {a : ι → Low Q E} {y : Fin n → E → 𝓞 K}

variable {F κ : Type} {W : View Plane F} {b : κ → Low Q F} {z : Fin n → F → 𝓞 K}

variable {ℓ α x : ℝ}

def FreeTag (Q : DigitPrime K) (V : View Plane E) (y : Fin n → E → 𝓞 K) : Prop :=
  ∀ {k : Type} [Field k] {l : ℕ} {A : SpectralAlgebra k l} (t : CoreTest K A E),
    (Q.q : k) ≠ 0 → t.Available V → ∀ (j : Fin n) (P : Momentum), P.s = 1 → A.Pass l (t.eval (y j)) P

def depth (α ℓ : ℝ) (t : Low Q E) := min t.v (α*ℓ/t.s)
def site (α ℓ : ℝ) (t : Low Q E) := depth α ℓ t • axis
def expand (V : View Plane E) [Finite ι] (a : ι → Low Q E) (α ℓ : ℝ) :=
  V ⊔ View.join (fun j => View.copy (site α ℓ (a j)) (a j).x)

private lemma coord {P : Momentum} {f : ℝ} (h : P.s = f) (d : ℝ) :
    P.coord (d • axis) = ↑(d*f) := by
  have haxis : P.coord axis = P.s := by
    unfold Momentum.s
    apply congrArg P.coord
    ext i
    fin_cases i <;> simp
  rw [Momentum.coord_smul,haxis,h,EReal.coe_mul]

lemma adequate (t : Low Q E) (ha : 3/4 < α)
    {P : Momentum} {f : ℝ} (h : P.s = f) (hm : ℓ*f ∈ t.S.carrier)
    (hg : ((3/4 : ℝ) : EReal) < P.coord t.dest) :
    ((3/4 : ℝ) : EReal) < P.coord (site α ℓ t) := by
  rw [Low.dest,coord h,EReal.coe_lt_coe_iff] at hg
  rw [site,coord h,EReal.coe_lt_coe_iff,depth]
  rcases min_choice t.v (α*ℓ/t.s) with e|e
  · rwa [e]
  rw [e,div_mul_eq_mul_div, mul_assoc]
  exact ha.trans_le ((le_div_iff₀ t.s_pos).mpr
    (mul_le_mul_of_nonneg_left (t.s_le hm) (by linarith)))

lemma remove [Fintype ι] (adm : Span.Allowed Q s C x V a y)
    (hl : ℓ ∈ s.core.carrier) (ha : 3/4 < α) : FreeTag Q (expand V a α ℓ) y := by
  intro k _ l A t hq av j P hP
  let t' : TagTest Q s (last A s.m_pos) E :=
    { red := t.red, φ := t.φ, q_ne := hq, l := ℓ, mem := hl }
  have good : t'.Good V a := by
    constructor
    · intro u w hw R hg
      exact (last_pass A s.m_pos s.m_pos _ _).mpr
        (av (hw.mono (View.center_mono le_sup_left)) hg)
    intro i P' f hf hm hg
    have held : (expand V a α ℓ).center.Has (site α ℓ (a i)) (a i).x :=
      fun _ _ rel => rel.1.2 i rfl
    exact (last_pass A s.m_pos one_pos _ _).mpr
      (av (held.holds.map t.red) (adequate _ ha hf hm hg))
  exact (last_pass A s.m_pos s.m_pos _ _).mp (adm.tag t' good j P hP)

#print axioms adequate
#print axioms remove
end OrbArithmetic.Envelope
