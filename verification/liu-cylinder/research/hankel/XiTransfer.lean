import XiPersistent

/-! Transfer all thresholds on the same finite progression. -/
noncomputable section
namespace XiTent
open XiTail Real Finset Filter

def FrequentSmall (D : ℕ → ℕ → ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ N : ℕ, ∃ n ≥ max N 2,
    Tail (Ico n (n^2)) wt (D n) ((n:ℝ)^ε)

theorem tail_shift {n : ℕ} (hn : 2 ≤ n) {E B : ℝ} {D F : ℕ → ℝ}
    (he : ∀ k ∈ Ico n (n^2), F k ≤ D k + E)
    (h : Tail (Ico n (n^2)) wt D B) :
    Tail (Ico n (n^2)) wt F (max (2*B) (4*log n*E)) := by
  intro t ht
  rcases le_total t (2*E) with hl | hl
  · apply le_trans _ (le_max_right _ _)
    have hw : (∑ k ∈ (Ico n (n^2)).filter (fun k => t ≤ F k), wt k) ≤ 2*log n :=
      (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun i _ _ => by unfold wt; positivity)).trans
        (harmonic hn)
    have hp : 0 ≤ log n := log_nonneg (by exact_mod_cast (show 1 ≤ n by omega))
    apply le_trans (mul_le_mul_of_nonneg_left hw ht.le)
    nlinarith
  apply le_trans _ (le_max_left _ _)
  have sub : (Ico n (n^2)).filter (fun k => t ≤ F k) ⊆
      (Ico n (n^2)).filter (fun k => t/2 ≤ D k) := by
    intro k hk
    obtain ⟨hi,hk'⟩ := mem_filter.mp hk
    exact mem_filter.mpr ⟨hi,by linarith [he k hi]⟩
  apply le_trans (mul_le_mul_of_nonneg_left (sum_le_sum_of_subset_of_nonneg (f:=wt) sub
    (fun i _ _ => by unfold wt; positivity)) ht.le)
  linarith [h (t/2) (by linarith)]

def tolerance (K : Type) [Field K] [NumberField K] (n : ℕ) : ℝ :=
  1 + 16*(Module.finrank ℚ K:ℝ)*log n

variable (K : Type) [Field K] [NumberField K]

theorem scale_small {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, 4*log n*tolerance K n ≤ (n:ℝ)^ε ∧ 2*(n:ℝ)^(ε/2) ≤ (n:ℝ)^ε := by
  obtain ⟨M,hm⟩ := absorb (show 0 < ε/4 by linarith)
  let b : ℝ := 4*(1+16*(Module.finrank ℚ K:ℝ))
  have hr := (tendsto_rpow_atTop (show 0 < ε/2 by linarith)).comp
    (tendsto_natCast_atTop_atTop (R:=ℝ))
  filter_upwards [eventually_ge_atTop M, eventually_ge_atTop (2:ℕ),
    hr.eventually (eventually_ge_atTop (max b 2))] with n hn hn2 hn'
  change max b 2 ≤ (n:ℝ)^(ε/2) at hn'
  have hp : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hl := log_nonneg (by exact_mod_cast (show 1 ≤ n by omega) : (1:ℝ) ≤ n)
  have hz := hm n hn
  have hu : (n:ℝ)^(ε/4)*(n:ℝ)^(ε/4) = (n:ℝ)^(ε/2) := by
    rw [← Real.rpow_add hp,show ε/4+ε/4 = ε/2 by ring]
  have hv : (n:ℝ)^(ε/2)*(n:ℝ)^(ε/2) = (n:ℝ)^ε := by rw [← Real.rpow_add hp,add_halves]
  have hh : tolerance K n ≤ (1+16*(Module.finrank ℚ K:ℝ))*(n:ℝ)^(ε/4) := by
    unfold tolerance
    nlinarith [mul_le_mul_of_nonneg_left (show log n ≤ (n:ℝ)^(ε/4) by linarith)
      (Nat.cast_nonneg (α:=ℝ) (Module.finrank ℚ K))]
  constructor
  · have hw : 0 ≤ tolerance K n := by unfold tolerance; positivity
    calc
      _ ≤ 4*(n:ℝ)^(ε/4)*((1+16*(Module.finrank ℚ K:ℝ))*(n:ℝ)^(ε/4)) :=
        mul_le_mul (by linarith) hh hw (by positivity)
      _ = b * (n:ℝ)^(ε/2) := by rw [← hu]; unfold b; ring
      _ ≤ _ := (mul_le_mul_of_nonneg_right (max_le_iff.mp hn').1 (by positivity)).trans_eq hv
  · exact (mul_le_mul_of_nonneg_right (max_le_iff.mp hn').2 (by positivity)).trans_eq hv

theorem transfer {D F : ℕ → ℕ → ℝ}
    (ha : ∀ᶠ n : ℕ in atTop, ∀ k ∈ Ico n (n^2), F n k ≤ D n k + tolerance K n)
    (h : FrequentSmall D) : FrequentSmall F := by
  intro ε he N
  obtain ⟨M,hm⟩ := eventually_atTop.1 ((scale_small K he).and ha)
  obtain ⟨n,hn,hg⟩ := h (ε/2) (by linarith) (max N M)
  obtain ⟨⟨h1,h2⟩,h3⟩ := hm n (by omega)
  exact ⟨n,by omega,fun t ht => (tail_shift (by omega : 2 ≤ n) h3 hg t ht).trans (max_le h2 h1)⟩

#print axioms tail_shift
#print axioms scale_small
#print axioms transfer
end XiTent
end
