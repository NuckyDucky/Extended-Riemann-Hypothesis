import GreenGridTranslate

/-! A fixed half-width grid with a uniform error tolerance across all
directions and deletions. The cofinal signed prime bound is explicit. -/
noncomputable section
namespace GreenGrid.Direct
open Real Filter NumberField Finset FieldTarget FieldTarget.PrimePairs AxisSparse
open OAI.NumberTheory.ExtendedRiemannHypothesis.Primes
open scoped Classical
variable {K : Type} [Field K] [NumberField K] {q : ℕ} {P : ScaleParams}

open scoped Topology

def AreaGuard (K : Type) [Field K] [NumberField K] (J : ℕ)
    (use : Gal(K/ℚ) → Prop) : Prop :=
  ∀ P : ScaleParams, P.J = J → ∃ q : ℕ, 1 < q ∧ ∃ ε : ℝ, 0 < ε ∧ ε < 1 ∧
  Along q P (fun s => ∀ a : ℝ, 0 ≤ a → a < P.c/2 →
    ∀ᶠ τ : ℝ in 𝓝[>] 0, ∀ᶠ n : ℕ in atTop, ∀ g : Gal(K/ℚ), use g →
    ∀ R : Choices, (∀ u, sparse s (exp u) (R u)) →
    ((inexpensive s g R a ((1-ε)*(edge s)^2) τ n).card:ℝ) < P.c/4 * log s.m)

variable {J : ℕ} {use : Gal(K/ℚ) → Prop}

theorem area_of_margin (h : MarginGuard K J use) : AreaGuard K J use := by
  intro P hp
  have hc := P.c_pos
  have hz : 0 < P.c/4 := by positivity
  obtain ⟨q,hq,α,ha,ha',along⟩ := h (resize P (P.c/4) hz) hp
  have he : 0 < 1-α^2 := sub_pos.mpr (pow_lt_one₀ ha.le ha' (by decide))
  refine ⟨q,hq,1-α^2,he,sub_lt_self _ (pow_pos ha 2),along.mono ?_⟩
  intro k hk s hb a h₀ h₁
  let L := (1-(1-α^2))*(edge s)^2
  have hL : (α*edge s)^2 ≤ L := le_of_eq (by unfold L; ring)
  have every (g : Gal(K/ℚ)) :
      ∀ᶠ τ : ℝ in 𝓝[>] 0, ∀ᶠ n : ℕ in atTop, use g →
        ∀ R : Choices, (∀ u, sparse s (exp u) (R u)) →
          ((inexpensive s g R a L τ n).card:ℝ) < P.c/4 * log s.m := by
    by_cases hg : use g
    · have stop (s' : Scale q (resize P (P.c/4) hz)) (hb' : s'.b = s.b) (hm' : s'.m = s.m) :
          ¬ ∀ t ∈ s'.H.carrier, base K q + α * edge s ≤ reading s' g t := by
        have hh := hk s' (hb'.trans hb) g hg
        have ee : edge s' = edge s := by rw [edge,edge,hb',hm']
        rwa [ee] at hh
      exact (area_count hz le_rfl h₀ h₁ (mul_pos ha (edge_pos s)) stop).mono
        fun _ hτ => hτ.mono fun _ hn _ R hr => hn R hr L hL
    · exact Eventually.of_forall fun _ => Eventually.of_forall fun _ h => (hg h).elim
  exact (eventually_all.mpr every).mono fun _ ht => eventually_all.mpr ht

theorem rows_of_area (h : AreaGuard K J use) : RowCheck K J use := by
  intro P hp
  have hc := P.c_pos
  obtain ⟨q,hq,ε,he,he',along⟩ := h P hp
  refine ⟨q,hq,ε,he,he',along.mono ?_⟩
  intro k hk s hb g hg
  obtain ⟨τ,hτ,ht⟩ := ((hk s hb 0 le_rfl (half_pos hc)).and eventually_mem_nhdsWithin).exists
  obtain ⟨n,hn⟩ := hτ.exists
  let R : Choices := fun u => nearSet (active s (exp u)) (s.b^99)
  have hr : ∀ u, sparse s (exp u) (R u) := local_rows s
  refine ⟨R,hr,P.c/2,0,(half_pos hc).le,half_lt_self hc,le_rfl,by linarith,n,?_⟩
  have hm := log_pos (show 1 < (s.m:ℝ) by exact_mod_cast (show 1 < s.m from s.m_ge))
  have sub := card_le_card (live_sub s g R 0 ((1-ε)*(edge s)^2)
    (show 0 ≤ τ from (show 0 < τ from ht).le) n)
  exact (Nat.cast_le.mpr sub).trans_lt ((hn g hg R hr).trans
    (mul_lt_mul_of_pos_right (by linarith only [hc]) hm))

theorem area_iff_rows : AreaGuard K J use ↔ RowCheck K J use :=
  ⟨rows_of_area, fun h => area_of_margin (margin_of_rows h)⟩

theorem at_100000 (K : Type) [Field K] [NumberField K] :
    (RowCheck ℚ 100000 (fun g => g = 1) ∧ RowCheck K 100000 (fun g => g ≠ 1)) ↔
    (MarginGuard ℚ 100000 (fun g => g = 1) ∧ MarginGuard K 100000 (fun g => g ≠ 1)) :=
  two_translations K 100000

theorem pair_of_integrals (hr : AreaGuard ℚ J (fun g => g = 1))
    (hf : AreaGuard K J (fun g => g ≠ 1)) : Pair K J :=
  row_pair (rows_of_area hr) (rows_of_area hf)

#print axioms area_of_margin
#print axioms rows_of_area
#print axioms area_iff_rows
#print axioms at_100000
#print axioms pair_of_integrals
end GreenGrid.Direct
