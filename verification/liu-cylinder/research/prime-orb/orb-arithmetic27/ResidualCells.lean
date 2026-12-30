import ResidualTrade

/-! ## How many refinements an obligatorily retained answer needs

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

variable {S I : Type} {M j k : ℕ} {u : S → I} {f : S → T}

def units (M k : ℕ) := (k + M - 1) / M

lemma units_iff (hm : 0 < M) : units M k ≤ j ↔ k ≤ j * M := by
  rw [units,← Nat.lt_succ_iff,Nat.div_lt_iff_lt_mul hm,Nat.succ_mul]
  omega

lemma units_cover (hm : 0 < M) : k ≤ units M k * M :=
  (units_iff hm).mp le_rfl

lemma units_upper (M k : ℕ) : units M k * M ≤ k + M - 1 :=
  Nat.div_mul_le_self .. 

lemma units_small (hm : 0 < M) (hk : 0 < k) (h : k ≤ M) : units M k = 1 := by
  apply le_antisymm ((units_iff hm).mpr (by simpa))
  by_contra! he
  have := (units_iff (k:=k) (j:=0) hm).mp (by omega)
  simp at this
  omega

def cell (u : S → I) (f : S → T) (i : I) (t : T) := {s | u s = i ∧ f s = t}

variable [Fintype S]

def largestCell (u : S → I) (f : S → T) (i : I) :=
  Finset.univ.sup (fun s => Nat.card (cell u f i (f s)))

lemma cell_le (u : S → I) (f : S → T) (i : I) (t : T) :
    Nat.card (cell u f i t) ≤ largestCell u f i := by
  by_cases h : ∃ s, f s = t
  · obtain ⟨s,rfl⟩ := h
    exact Finset.le_sup (f:=fun s => Nat.card (cell u f i (f s))) (Finset.mem_univ s)
  have e : cell u f i t = ∅ :=
    Set.eq_empty_iff_forall_notMem.mpr fun s hs => h ⟨s,hs.2⟩
  simp [e]

lemma top_cell [Nonempty S] (u : S → I) (f : S → T) (i : I) :
    ∃ t, largestCell u f i = Nat.card (cell u f i t) := by
  obtain ⟨s,_,hs⟩ := Finset.univ.exists_max_image
    (fun s => Nat.card (cell u f i (f s))) Finset.univ_nonempty
  exact ⟨f s,le_antisymm (Finset.sup_le hs) (cell_le ..)⟩

def slotsFor (u : S → I) (f : S → T) (M : ℕ) (i : I) :=
  units M (largestCell u f i)

def width [Fintype I] (u : S → I) (f : S → T) (M : ℕ) := ∑ i, slotsFor u f M i

def loadAt (k M : ℕ) := (k : ℝ) / (min k M : ℕ)
def fractional [Fintype I] (u : S → I) (f : S → T) (M : ℕ) :=
  ∑ i, loadAt (largestCell u f i) M

#print axioms units_iff
#print axioms units_cover
#print axioms units_upper
#print axioms units_small
#print axioms cell_le
#print axioms top_cell
end OrbArithmetic.Residual
