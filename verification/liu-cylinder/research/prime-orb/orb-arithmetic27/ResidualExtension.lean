import ResidualCount

/-! ## Arbitrary additional observations at a specified price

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

variable {L B : ℝ} {U : View Plane E} [Finite E] [Nonempty E] [Fintype ι]

/-- An extension may provide arbitrary extra readings. Only its price enters. -/
structure Extension (G : ColdPrice K) (J : ColdPrice (ZMod Q.q))
    (V : View Plane E) (a : ι → Low Q E) (n : ℕ) (B : ℝ) (U : View Plane E) : Prop where
  includes : V.withLows a ≤ U
  cost : J.center U ≤ G.center V + charge a + n * B

lemma free {D : Type} [Field D] {H : ColdPrice D} {i : K →+* D} {b r : ℝ}
    (red : IsReduction (H.global i) Q.res J) (low : LowOK V n a b r) :
    Extension (H.restrict i) J V a n 0 (V.withLows a) :=
  ⟨le_rfl, by simpa using base red low⟩

omit [Nonempty E] in
lemma read (p : E → T) (hp : jointGain G J V a n p ≤ B) (hn : 0 < n) :
    Extension G J V a n B (V.withLows a ⊔ View.copy finalSite p) := by
  have np : 0 < (n:ℝ) := by exact_mod_cast hn
  unfold jointGain at hp
  rw [div_le_iff₀ np] at hp
  exact ⟨le_sup_left,by linarith only [hp]⟩

lemma Extension.upper (h : Extension G J V a n B U) (hn : 0 < n)
    (f : E → X) {M : ℕ} (bound : ∀ b, Nat.card (fibre (key U) f b) ≤ M) :
    jointGain G J V a n f ≤ log M / n / 100 + B := by
  have c := copy J f _ (held _) bound
  have inc := J.center_mono (sup_le_sup h.includes (le_refl (View.copy finalSite f)))
  have np : 0 < (n:ℝ) := by exact_mod_cast hn
  unfold jointGain
  rw [div_le_iff₀ np,add_mul,div_mul_eq_mul_div,div_mul_cancel₀ _ np.ne']
  linear_combination c + inc + h.cost

theorem Extension.count (h : Extension G J V a n B U) (hn : 0 < n)
    [Finite T] [Nonempty T] (ans : E → T) (f : T → X)
    (hp : price f n - L ≤ jointGain G J V a n (f ∘ ans)) :
    ∃ e, (Nat.card (Set.range f):ℝ) ≤
      factor n (L+B) * Nat.card (block (key U) (f ∘ ans) e) := by
  obtain ⟨e,he⟩ := maximum (key U) (f ∘ ans)
  have h' := hp.trans (h.upper hn _ he)
  refine ⟨e,from_price hn Nat.card_pos ?_ ?_⟩
  · rw [Nat.card_coe_set_eq,block,Set.ncard_pos (finite _ _ _)]
    exact ⟨_,mem _ _ e⟩
  · unfold price at h'
    linarith only [h']

#print axioms free
#print axioms read
#print axioms Extension.upper
#print axioms Extension.count
end OrbArithmetic.Residual
