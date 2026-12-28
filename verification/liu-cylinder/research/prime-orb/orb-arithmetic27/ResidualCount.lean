import ResidualCopy

/-! ## An arithmetic lower bound forces a large common observation class

Uses the OpenAI math plane and price API, revision
0a7d702ba75db81ba09de7600adeefcd637588c1, Apache-2.0.
-/
noncomputable section
namespace OrbArithmetic.Residual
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

open OrbArithmetic.Channel
variable {T Y : Type} {G : ColdPrice K} {J : ColdPrice (ZMod Q.q)}

variable {S : Type} {A L : ℝ}

/-- The complete set of answer values on one final observation class. -/
def block (g : E → Y) (z : E → S) (e : E) := fibre g z (g e)
def family (g : E → Y) (z : E → S) := Set.range (block g z)

lemma mem (g : E → Y) (z : E → S) (e : E) : z e ∈ block g z e :=
  ⟨e,rfl,rfl⟩

lemma on_class {g : E → Y} {z : E → S} {e u : E} (h : g u = g e) : z u ∈ block g z e :=
  ⟨u,h,rfl⟩

theorem maximum [Finite E] [Nonempty E] (g : E → Y) (z : E → S) :
    ∃ e : E, ∀ b, Nat.card (fibre g z b) ≤ Nat.card (block g z e) := by
  let := Fintype.ofFinite E
  obtain ⟨e,_,he⟩ := Finset.univ.exists_max_image (fun e => Nat.card (block g z e))
    Finset.univ_nonempty
  refine ⟨e,fun b => ?_⟩
  by_cases h : ∃ u, g u = b
  · obtain ⟨u,rfl⟩ := h
    exact he u (Finset.mem_univ u)
  have eq : fibre g z b = ∅ := Set.eq_empty_iff_forall_notMem.mpr fun _ ⟨u,hu,_⟩ => h ⟨u,hu⟩
  simp [eq]

def factor (n : ℕ) (L : ℝ) := exp (100*n*L)
lemma factor_pos (n : ℕ) (L : ℝ) : 0 < factor n L := exp_pos _

lemma from_price {r M : ℕ} (hn : 0 < n) (hr : 0 < r) (hm : 0 < M)
    (hp : log r / n / 100 - L ≤ log M / n / 100) :
    (r:ℝ) ≤ factor n L * M := by
  have np : 0 < (n:ℝ) := by exact_mod_cast hn
  have mp : 0 < (M:ℝ) := by exact_mod_cast hm
  have rp : 0 < (r:ℝ) := by exact_mod_cast hr
  rw [div_right_comm (log (r:ℝ)),div_right_comm (log (M:ℝ)),sub_le_iff_le_add,
    ← mul_div_cancel_right₀ L np.ne',← add_div,div_le_div_iff_of_pos_right np] at hp
  rw [← log_le_log_iff rp (mul_pos (factor_pos ..) mp),
    log_mul (factor_pos ..).ne' mp.ne',factor,log_exp]
  linear_combination 100 * hp

variable [Finite E] [Nonempty E] [Fintype ι] {D : Type} [Field D] {H : ColdPrice D}
  {i : K →+* D} {B R : ℝ}

theorem count (red : IsReduction (H.global i) Q.res J) (low : LowOK V n a B R)
    (hn : 0 < n) [Finite T] [Nonempty T] (ans : E → T) (f : T → X)
    (hp : price f n - L ≤ jointGain (H.restrict i) J V a n (f ∘ ans)) :
    ∃ e, (Nat.card (Set.range f):ℝ) ≤
      factor n L * Nat.card (block (key (V.withLows a)) (f ∘ ans) e) := by
  obtain ⟨e,he⟩ := maximum (key (V.withLows a)) (f ∘ ans)
  refine ⟨e,from_price hn Nat.card_pos ?_ (hp.trans (gain red low _ he))⟩
  rw [Nat.card_coe_set_eq,block,Set.ncard_pos (finite _ _ _)]
  exact ⟨_,mem _ _ e⟩

#print axioms maximum
#print axioms from_price
#print axioms count
end OrbArithmetic.Residual
