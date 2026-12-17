import LiuAverageComparison

/-! Audit of the height comparison. Fixing either endpoint puts all
the arithmetic in the opposite inequality. Even a single common
height and pair of losses for the whole mesh work if and only if the
original prime test holds, when the three numbers are free. -/
noncomputable section
namespace FieldTarget.LiuAverage
open Filter Topology LiuPrime

theorem endpoint_test (M m R L I : ℝ) :
    (let y := M - 3*L - 2*I
     M - 3*L ≤ y + 2*I ∧ (y ≤ M - m*R + L ↔ m*R ≤ 4*L + 2*I)) ∧
    (let y := M - m*R + L
     y ≤ M - m*R + L ∧ (M - 3*L ≤ y + 2*I ↔ m*R ≤ 4*L + 2*I)) := by
  dsimp
  constructor
  · exact ⟨by linarith, ⟨fun h => by linarith,fun h => by linarith⟩⟩
  · exact ⟨le_rfl, ⟨fun h => by linarith,fun h => by linarith⟩⟩

variable (K : Type) [Field K] [NumberField K]

/-- Here y, L and I are chosen only once, before both the shift i
and the initial row n. M and m are arbitrary prescribed scales. -/
def CommonHeightTest (M m : ℝ → ℝ → ℝ) : Prop :=
  ∃ᶠ δ : ℝ in 𝓝[>] (0:ℝ), ∃ C : ℝ, 0 ≤ C ∧ ∃ᶠ T : ℝ in atTop,
    ∃ (D : ℕ) (y L I : ℝ), 0 ≤ L ∧ 0 ≤ I ∧ 4*L + 2*I ≤ m δ T*C*tolerance δ T ∧
      M δ T - 3*L ≤ y + 2*I ∧
      ∀ i : ℕ, (i:ℝ)/T ≤ δ*T →
        ∃ P : Finset Nat.Primes, support δ T i P ∧ (∀ p ∈ P, Split K p ↔ p.val ∣ D) ∧
          ∀ n ≤ length T, y ≤ M δ T -
            m δ T*(meanRow (Module.finrank ℚ K) D δ T i P n - 1/2) + L

theorem common_height_test_iff (M m : ℝ → ℝ → ℝ) (hm : ∀ δ T, 0 < m δ T) :
    CommonHeightTest K M m ↔ LiuPrime.Test K := by
  constructor
  · intro h
    apply (iff_test K).mp
    apply h.mono
    rintro δ ⟨C,hC,hT⟩
    refine ⟨C,hT.mono ?_⟩
    rintro T ⟨D,y,L,I,hL,hI,hb,hl,hi⟩
    refine ⟨D,?_⟩
    intro i h
    obtain ⟨P,hs,hD,hr⟩ := hi i h
    refine ⟨P,hs,hD,0,Nat.zero_le _,?_⟩
    exact (row_common_height_iff _ _ _ _ _ _ _ _ (M δ T) _ (hm δ T) hC).mp
      ⟨y,L,I,hL,hI,hb,hl,hr 0 (Nat.zero_le _)⟩
  · intro h
    have hsmall : ∀ᶠ δ : ℝ in 𝓝[>] (0:ℝ), 0 < δ ∧ δ < 1/16 :=
      Ioo_mem_nhdsGT (by norm_num : (0:ℝ) < 1/16)
    apply (h.and_eventually hsmall).mono
    rintro δ ⟨⟨C,hC⟩,hd,hδ⟩
    let A := max (inflate C) 0
    have ha : 0 ≤ A := le_max_right _ _
    refine ⟨A,ha,(hC.and_eventually (eventually_ge_atTop 128)).mono ?_⟩
    rintro T ⟨hgood,hT⟩
    let L := m δ T*A*tolerance δ T/4
    have ht : 0 < tolerance δ T := Real.exp_pos _
    have hm' := hm δ T
    have hL : 0 ≤ L := by unfold L; positivity
    refine ⟨selector K T,M δ T-3*L,L,0,hL,le_rfl,by unfold L; linarith,by linarith,?_⟩
    intro i hi
    obtain ⟨P,hs,hb⟩ := hgood i hi
    have hD := selector_spec K hd hδ.le hT hi hs
    refine ⟨P,hs,hD,?_⟩
    intro n hn
    have hrow := (compare K hd hδ.le hT hi hs hD hn).2 hb
    have hae : inflate C*tolerance δ T ≤ A*tolerance δ T :=
      mul_le_mul_of_nonneg_right (le_max_left _ _) ht.le
    unfold L
    linarith only [mul_le_mul_of_nonneg_left hrow hm'.le,
      mul_le_mul_of_nonneg_left hae hm'.le]

theorem common_height_bound_iff (M m : ℝ → ℝ → ℝ) (hm : ∀ δ T, 0 < m δ T) :
    (∀ (F : Type) [Field F] [NumberField F] [IsGalois ℚ F], CommonHeightTest F M m) ↔
      LiuPrime.Bound := by
  constructor
  · intro h F _ _ _
    exact (common_height_test_iff F M m hm).mp (h F)
  · intro h F _ _ _
    exact (common_height_test_iff F M m hm).mpr (h F)

end FieldTarget.LiuAverage
end

#print axioms FieldTarget.LiuAverage.endpoint_test
#print axioms FieldTarget.LiuAverage.common_height_test_iff
#print axioms FieldTarget.LiuAverage.common_height_bound_iff
