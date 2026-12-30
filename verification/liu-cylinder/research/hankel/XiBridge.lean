import XiPressure
import XiPrice

/-! The prior Green tail is expressed with its original filtered progression.
The finite comparison has a factor of n and covers the right half of
the last dyadic interval. No asymptotic prime estimate is imported. -/
noncomputable section
namespace XiTent
open FieldTarget NumberField Finset Real Filter ArtinPrimitiveRootsConjecture
open FieldTarget.NewtonReview SquareTest SquareTest.SpectralReview SquareTest.PrimeExpansion

variable (K : Type) [Field K] [NumberField K]

/-- GreenGridTail.lean in the independent cylinder vocabulary. -/
def gridTail (n r : ℕ) : ℝ :=
  ∑ i ∈ (Ico (n^2) (n^r)).filter (fun i => i%n = 0),
    width i * max (centeredSplitPrimeCellScore K i) 0

/-- Reindex as in GreenGridPowers.progression. -/
theorem progression {n r : ℕ} (hn : 0 < n) (hr : 1 ≤ r) :
    gridTail K n r = price K n (n^(r-1)) := by
  have hpow : n^r = n * n^(r-1) := by rw [← pow_succ',Nat.sub_add_cancel hr]
  have he : (Ico (n^2) (n^r)).filter (fun i => i%n = 0) =
      (Ico n (n^(r-1))).image (fun j => n*j) := by
    ext i
    simp only [mem_filter,mem_Ico,mem_image,hpow,sq]
    constructor
    · rintro ⟨⟨hl,hu⟩,hd⟩
      obtain ⟨j,hj⟩ := Nat.dvd_of_mod_eq_zero hd
      subst i
      exact ⟨j,⟨le_of_mul_le_mul_left hl hn,lt_of_mul_lt_mul_left hu hn.le⟩,rfl⟩
    · rintro ⟨j,⟨hl,hu⟩,rfl⟩
      exact ⟨⟨Nat.mul_le_mul_left _ hl, Nat.mul_lt_mul_of_pos_left hu hn⟩,
        Nat.mod_eq_zero_of_dvd (dvd_mul_right _ _)⟩
  rw [gridTail,he,sum_image (fun _ _ _ _ h => Nat.eq_of_mul_eq_mul_left hn h)]
  rfl

theorem tail_charge {n b : ℕ} (hn : 2 ≤ n) (hb : 2*n^2 ≤ b) {s : ℝ} (hs : 0 < s) :
    s * (∑ k ∈ centers K (greenNorm K) n s, wt k) ≤ 8 * n * price K n b := by
  have ht := tail_of_sum (Ico n (n^2)) wt (greenNorm K n)
    (fun k _ => by unfold wt; positivity)
    (fun k _ => div_nonneg (le_max_right _ _) (sqrt_nonneg _)) s hs
  refine le_trans ?_ (ht.trans (price_bound K hn hb))
  exact mul_le_mul_of_nonneg_left (sum_le_sum_of_subset_of_nonneg
    (centers_sub K (greenNorm K) n hs) (fun k _ _ => by unfold wt; positivity)) hs.le

theorem full_power {n r : ℕ} (hn : 2 ≤ n) (hr : 4 ≤ r) : 2*n^2 ≤ n^(r-1) := by
  calc
    _ ≤ n*n^2 := Nat.mul_le_mul_right _ hn
    _ = n^3 := by ring
    _ ≤ _ := Nat.pow_le_pow_right (by omega) (by omega)

theorem tail_to_blocks {r : ℕ} (hr : 4 ≤ r)
    (h : ∀ ε : ℝ, 0 < ε → ∀ N : ℕ, ∃ n ≥ max N 2, 8*(n:ℝ)*gridTail K n r ≤ (n:ℝ)^ε) :
    Blocks K (greenNorm K) := by
  intro ε he N
  obtain ⟨n,hn,ht⟩ := h ε he N
  have hn2 : 2 ≤ n := by omega
  rw [progression K (by omega : 0 < n) (by omega : 1 ≤ r)] at ht
  exact ⟨n,hn,fun _ hs _ => (tail_charge K hn2 (full_power hn2 hr) hs).trans ht⟩

variable [IsGalois ℚ K]

theorem tail_pressure (hf : CylinderThesis.Forced K) :
    ∃ ε : ℝ, 0 < ε ∧ ∃ N : ℕ, ∀ n ≥ max N 2, ∀ b : ℕ, 2*n^2 ≤ b →
      (n:ℝ)^ε < 32*n*price K n b := by
  obtain ⟨ε,he,N,hN⟩ := green_pressure K hf
  refine ⟨ε,he,N,?_⟩
  intro n hn b hb
  obtain ⟨t,ht,_,hm,_,_,hsub,_⟩ := hN n hn
  have hu := sum_le_sum_of_subset_of_nonneg (f:=wt) hsub
    (fun k _ _ => by unfold wt; positivity)
  have hcharge := tail_charge K (by omega : 2 ≤ n) hb (show 0 < t/4 by linarith)
  exact hm.trans_le ((mul_le_mul_of_nonneg_left hu ht.le).trans (by linarith only [hcharge]))

theorem progression_pressure (hf : CylinderThesis.Forced K) :
    ∃ ε : ℝ, 0 < ε ∧ ∃ N : ℕ, ∀ n ≥ max N 2, ∀ r : ℕ, 4 ≤ r →
      (n:ℝ)^ε < 32*n*gridTail K n r := by
  obtain ⟨ε,he,N,hN⟩ := tail_pressure K hf
  refine ⟨ε,he,N,?_⟩
  intro n hn r hr
  rw [progression K (by omega : 0 < n) (by omega : 1 ≤ r)]
  exact hN n hn _ (full_power (by omega) hr)

theorem progression_conclusion {r : ℕ} (hr : 4 ≤ r)
    (h : ∀ ε : ℝ, 0 < ε → ∀ N : ℕ, ∃ n ≥ max N 2, 8*(n:ℝ)*gridTail K n r ≤ (n:ℝ)^ε) :
    DedekindZetaRH K ∧ CylinderThesis.Region K ∧ ¬ CylinderThesis.Forced K ∧
    (∀ n, (freshMatrix K n).PosSemidef) ∧ uniformFloor K 1 :=
  green_blocks K (tail_to_blocks K hr h)

#print axioms progression
#print axioms tail_charge
#print axioms tail_to_blocks
#print axioms tail_pressure
#print axioms progression_pressure
#print axioms progression_conclusion
#print axioms block_ERH
#print axioms no_joint_ERH
end XiTent
end
