import GreenGridAreaCount

/-! An exact comparison of the remaining-pair criterion with a signed
single-prime inequality. No matrix obstruction or prior zero theorem. -/
noncomputable section
namespace GreenGrid.Direct
open Real Filter NumberField Finset FieldTarget FieldTarget.PrimePairs AxisSparse
open OAI.NumberTheory.ExtendedRiemannHypothesis.Primes
open scoped Classical
variable {K : Type} [Field K] [NumberField K] {q : ℕ} {P : ScaleParams}


def MarginGuard (K : Type) [Field K] [NumberField K] (J : ℕ)
    (use : Gal(K/ℚ) → Prop) : Prop :=
  ∀ P : ScaleParams, P.J = J → ∃ q : ℕ, 1 < q ∧ ∃ α : ℝ, 0 < α ∧ α < 1 ∧
    Along q P (fun s => ∀ g : Gal(K/ℚ), use g →
      ¬ ∀ t ∈ s.H.carrier, base K q + α * edge s ≤ reading s g t)

variable {J : ℕ} {use : Gal(K/ℚ) → Prop}

theorem margin_of_rows (h : RowCheck K J use) : MarginGuard K J use := by
  intro P hP
  obtain ⟨q,hq,ε,he,he',along⟩ := h P hP
  let α := 1-ε/4
  have ha : 0 < α := by unfold α; linarith
  have ha' : α < 1 := by unfold α; linarith
  have hh : 1-ε+ε/2 ≤ α^2 := by unfold α; nlinarith only [sq_nonneg ε]
  refine ⟨q,hq,α,ha,ha',(along.and_eventually (negligible hq P (half_pos he))).mono ?_⟩
  intro k hk s hb g hg hex
  obtain ⟨R,hr,rare'⟩ := hk.1 s hb g hg
  apply escape rare'
  intro u hu
  have high := hex _ hu
  have hpos := mul_pos ha (edge_pos s)
  have hsq := pow_le_pow_left₀ hpos.le (show α*edge s ≤ reading s g (exp u)-base K q
    by linarith only [high]) 2
  rw [response,ite_eq_left (by linarith only [high,hpos])]
  linarith only [hsq, split_rows (g := g) (hr u), charge g⁻¹ hu (hr u),
    mul_le_mul_of_nonneg_right (hk.2 s hb) (sq_nonneg (edge s)),
    mul_le_mul_of_nonneg_right hh (sq_nonneg (edge s))]

theorem rows_of_margin (h : MarginGuard K J use) : RowCheck K J use := by
  intro P hp
  have hc := P.c_pos
  have hz : 0 < P.c/4 := by positivity
  obtain ⟨q,hq,α,ha,ha',along⟩ := h (resize P (P.c/4) hz) hp
  have he : 0 < 1-α^2 := sub_pos.mpr (pow_lt_one₀ ha.le ha' (by decide))
  refine ⟨q,hq,1-α^2,he,sub_lt_self _ (pow_pos ha 2),along.mono ?_⟩
  intro k hk s hb g hg
  have stop (s' : Scale q (resize P (P.c/4) hz)) (hb' : s'.b = s.b) (hm' : s'.m = s.m) :
      ¬ ∀ t ∈ s'.H.carrier, base K q + α * edge s ≤ reading s' g t := by
    have hh := hk s' (hb'.trans hb) g hg
    have ee : edge s' = edge s := by rw [edge,edge,hb',hm']
    rwa [ee] at hh
  obtain ⟨τ,hτ,ht⟩ := ((area_count hz le_rfl le_rfl (half_pos hc)
    (mul_pos ha (edge_pos s)) stop).and eventually_mem_nhdsWithin).exists
  obtain ⟨n,hn⟩ := hτ.exists
  let R : Choices := fun u => nearSet (active s (exp u)) (s.b^99)
  have hr : ∀ u, sparse s (exp u) (R u) := local_rows s
  refine ⟨R,hr,P.c/2,0,(half_pos hc).le,half_lt_self hc,le_rfl,by linarith,n,?_⟩
  have hm := log_pos (show 1 < (s.m:ℝ) by exact_mod_cast (show 1 < s.m from s.m_ge))
  let L := (1-(1-α^2))*(edge s)^2
  have sub := card_le_card (live_sub s g R 0 L (show 0 ≤ τ from (show 0 < τ from ht).le) n)
  have hh := hn R hr L (le_of_eq (by unfold L; ring))
  exact (Nat.cast_le.mpr sub).trans_lt (hh.trans
    (mul_lt_mul_of_pos_right (by linarith only [hc]) hm))

theorem rows_iff_margin : RowCheck K J use ↔ MarginGuard K J use :=
  ⟨margin_of_rows,rows_of_margin⟩

theorem two_translations (K : Type) [Field K] [NumberField K] (J : ℕ) :
    (RowCheck ℚ J (fun g => g = 1) ∧ RowCheck K J (fun g => g ≠ 1)) ↔
    (MarginGuard ℚ J (fun g => g = 1) ∧ MarginGuard K J (fun g => g ≠ 1)) :=
  and_congr rows_iff_margin rows_iff_margin

#print axioms margin_of_rows
#print axioms rows_of_margin
#print axioms rows_iff_margin
#print axioms two_translations
end GreenGrid.Direct
