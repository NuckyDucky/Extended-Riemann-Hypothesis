import ResidualExtension

/-! ## Independent repetitions of the same visible labels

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

variable {S : Type} [Fintype S] {R : ℕ}

/-- All labels sharing one visible answer can be collapsed to any
smaller positive multiplicity, independently for each answer. -/
def pack (m : S → ℕ) (hm : ∀ s, 0 < m s)
    (u : S × Fin (R+1)) : Σ s, Fin (m s) :=
  ⟨u.1, if h : u.2.val < m u.1 then ⟨u.2.val,h⟩ else ⟨0,hm _⟩⟩

theorem multiplicities (m : S → ℕ) (hm : ∀ s, 0 < m s) (hr : ∀ s, m s ≤ R+1) :
    Nat.card (Set.range (pack (R:=R) m hm)) = ∑ s, m s := by
  have onto : Function.Surjective (pack (R:=R) m hm) := by
    rintro ⟨s,i⟩
    refine ⟨(s,⟨i.val,i.isLt.trans_le (hr s)⟩),?_⟩
    simp [pack,i.isLt]
  rw [onto.range_eq,Nat.card_univ,Nat.card_eq_fintype_card,Fintype.card_sigma]
  simp

theorem block_bound (g : E → Y) (ans : E → S × Fin (R+1))
    (m : S → ℕ) (hm : ∀ s, 0 < m s) (e : E) :
    Nat.card (block g (pack m hm ∘ ans) e) ≤
      ∑ s ∈ Finset.univ.filter (· ∈ block g (Prod.fst ∘ ans) e), m s := by
  let d := Finset.univ.filter (· ∈ block g (Prod.fst ∘ ans) e)
  let F := d.sigma fun s => (Finset.univ : Finset (Fin (m s)))
  have sub : block g (pack m hm ∘ ans) e ⊆ (F : Set (Σ s, Fin (m s))) := by
    rintro _ ⟨u,hu,rfl⟩
    exact Finset.mem_sigma.mpr ⟨Finset.mem_filter.mpr
      ⟨Finset.mem_univ _,u,hu,rfl⟩,Finset.mem_univ _⟩
  rw [Nat.card_coe_set_eq]
  refine (Set.ncard_le_ncard sub).trans ?_
  rw [Set.ncard_coe_finset]
  simp [F,Finset.card_sigma,d]

variable [Nonempty S] [Finite E] [Nonempty E] [Fintype ι]
  {L B : ℝ} {U : View Plane E}

/-- A uniform price guarantee forces large completion sets for any
choice of bounded integer multiplicities made after the extension. -/
theorem Extension.copies (h : Extension G J V a n B U) (hn : 0 < n)
    (ans : E → S × Fin (R+1))
    (hp : ∀ (X : Type) (f : S × Fin (R+1) → X),
      price f n - L ≤ jointGain G J V a n (f ∘ ans))
    (m : S → ℕ) (hm : ∀ s, 0 < m s) (hr : ∀ s, m s ≤ R+1) :
    ∃ e, (∑ s, (m s:ℝ)) ≤ factor n (L+B) *
      ∑ s ∈ Finset.univ.filter (· ∈ block (key U) (Prod.fst ∘ ans) e), (m s:ℝ) := by
  obtain ⟨e,b⟩ := h.count hn ans (pack m hm) (hp ..)
  rw [multiplicities _ _ hr,Nat.cast_sum] at b
  refine ⟨e,b.trans (mul_le_mul_of_nonneg_left ?_ (factor_pos ..).le)⟩
  rw [← Nat.cast_sum]
  exact Nat.cast_le.mpr (block_bound _ _ m hm e)

#print axioms multiplicities
#print axioms block_bound
#print axioms Extension.copies
end OrbArithmetic.Residual
