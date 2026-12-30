import GreenGridSites
import GreenQuatGuardPair

/-! Retain the smaller signed child. Every prolonged excess must survive
this subtraction on many grid segments, regardless of phase or depth. -/
noncomputable section
namespace GreenGrid.Direct
open Real Filter NumberField Finset FieldTarget FieldTarget.PrimePairs AxisSparse
open OAI.NumberTheory.ExtendedRiemannHypothesis.Primes
open scoped Classical
variable {K : Type} [Field K] [NumberField K] {q : ℕ} {P : ScaleParams}

open GreenQuatGuard (contrast contrast_eq)

def lower (x y : ℝ) := (x+y-contrast (x-y))/2

theorem lower_eq (x y : ℝ) : lower x y = min x y := by
  rw [lower,contrast_eq,abs_eq_max_neg]
  simp only [max_def,min_def]
  split_ifs <;> linarith

/-- Keep the two endpoints at depth zero and bisect at each subsequent step. -/
def sweep (f : ℝ → ℝ) : ℕ → ℝ → ℝ → ℝ
  | 0, l, r => lower (f l) (f r)
  | n+1, l, r => lower (sweep f n l ((l+r)/2)) (sweep f n ((l+r)/2) r)

theorem survives {f : ℝ → ℝ} {L l r : ℝ} (n : ℕ) (hlr : l ≤ r)
    (h : ∀ u ∈ Set.Icc l r, L ≤ f u) : L ≤ sweep f n l r := by
  induction n generalizing l r with
  | zero =>
    rw [sweep,lower_eq]
    exact le_min (h l ⟨le_rfl,hlr⟩) (h r ⟨hlr,le_rfl⟩)
  | succ n ih =>
    rw [sweep,lower_eq]
    have ha : l ≤ (l+r)/2 := by linarith
    have hb : (l+r)/2 ≤ r := by linarith
    exact le_min (ih ha (fun u hu => h u ⟨hu.1,hu.2.trans hb⟩))
      (ih hb (fun u hu => h u ⟨ha.trans hu.1,hu.2⟩))

/-- One witness is enough. For fixed c, δ=c/2 uses at most
floor(4 log b / c) + 1 segments even at arbitrarily large J. -/
def rare (s : Scale q P) (L : ℝ) (f : ℝ → ℝ) : Prop :=
  ∃ δ a : ℝ, 0 ≤ δ ∧ δ < P.c ∧ 0 ≤ a ∧ a < P.c-δ ∧ ∃ n : ℕ,
    ((hits s.b P.c δ a (fun y => L ≤ sweep f n y (y+δ))).card : ℝ) < P.c * log s.m

variable {s : Scale q P} {g : Gal(K/ℚ)}

theorem escape {L : ℝ} {f : ℝ → ℝ} (h : rare s L f)
    (bad : ∀ u : ℝ, exp u ∈ s.H.carrier → L ≤ f u) : False := by
  obtain ⟨δ,a,hδ,hd,_,ha,n,hn⟩ := h
  exact hn.not_ge (frequent_hits (s := s) hδ hd ha _
    (fun y hy => survives n (le_add_of_nonneg_right hδ) (fun u hu => bad u (hy u hu))))

def deleted (s : Scale q P) (g : Gal(K/ℚ)) (D : ℝ → Finset Nat.Primes) (u : ℝ) :=
  ∑ p ∈ active s (exp u) \ D u, primeWeight g⁻¹ p

/-- The threshold is unchanged in the first option. The second and third
use the separated pairs and adaptive deletion estimates respectively. -/
def checkSites (s : Scale q P) (g : Gal(K/ℚ)) : Prop :=
  rare s (base K q + edge s) (fun u => reading s g (exp u)) ∨
  rare s (47/48 * (edge s)^2) (fun u => centered s g (exp u)) ∨
  ∃ D : ℝ → Finset Nat.Primes, (∀ u, (D u).card ≤ 3*s.m*s.b^97) ∧
    rare s (base K q + 3/4 * edge s) (deleted s g D)

theorem stops (hs : late s) (h : checkSites s g) : ¬ s.Excess g := by
  intro hex
  rcases h with h|h|⟨D,hD,h⟩
  · exact escape h fun u hu => hex _ hu
  · exact escape h fun _ hu => mandatory hs hex hu
  · apply escape h
    intro u hu
    let A := active s (exp u)
    have hcount := (card_le_card (inter_subset_right (s₁ := A) (s₂ := D u))).trans (hD u)
    have he := after_deletion hs hex hu (inter_subset_left (s₁ := A) (s₂ := D u)) hcount
    have eq : A \ (A ∩ D u) = A \ D u := by ext p; simp
    change base K q + 3/4 * edge s ≤ ∑ p ∈ A \ (A ∩ D u), primeWeight g⁻¹ p at he
    rw [eq] at he
    exact he

/-- A base may have different witnesses for different directions and powers. -/
def DirectCheck (K : Type) [Field K] [NumberField K] (J : ℕ) (use : Gal(K/ℚ) → Prop) : Prop :=
  ∀ P : ScaleParams, P.J = J → ∃ q : ℕ, 1 < q ∧
    Along q P (fun s => ∀ g : Gal(K/ℚ), use g →
      checkSites s g ∨ GreenQuatGuard.bill g P q s.b s.m < (P.c^3/16)*log s.m*edge s)

theorem to_guard {J : ℕ} {use : Gal(K/ℚ) → Prop} (h : DirectCheck K J use) :
    Guard K J use := by
  intro P hp
  obtain ⟨q,hq,h⟩ := h P hp
  refine ⟨q,hq,(h.and_eventually (cofinal hq P)).mono ?_⟩
  intro k hk s hb g hg hex
  rcases hk.1 s hb g hg with h|h
  · exact stops (hk.2 s hb) h hex
  · exact h.not_ge (GreenQuatGuard.mesh_bound s g hq hex)

theorem pair {J : ℕ} (hr : DirectCheck ℚ J (fun g => g = 1))
    (hf : DirectCheck K J (fun g => g ≠ 1)) : Pair K J := ⟨to_guard hr,to_guard hf⟩

#print axioms lower_eq
#print axioms survives
#print axioms escape
#print axioms stops
#print axioms to_guard
#print axioms pair
end GreenGrid.Direct
