import GreenGridScale
import RelativeERH
import XiPressure

/-!
# Caps to Blocks in one kernel environment

Joins the GreenGrid cap (`GreenGrid.Pair`, 2b0a04f2) and the Xi Blocks target
(d78f54c9) through `RelativeERH.from_right`. The only premise beyond the caps
is the classical von Koch bound `RootBound`. `RootBound`, `norm_le_rpow` and
`critical_of_root` are copied from tmp/xi24836955/XiConverse.lean.

OPENAI MARKS: `IsContinuation` and the reflection inside `existsContinuation`
(0a7d702b, Apache-2.0). Tensor geometry: none used. `Pair` is a hypothesis.
-/
noncomputable section
namespace ClassChebotarev.CapToBlocks
open XiTent XiTail Real Finset Filter
open FieldTarget NumberField ArtinPrimitiveRootsConjecture
open OAI.NumberTheory.ExtendedRiemannHypothesis

def RootBound (P : ℝ → ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ X₀ : ℝ, ∀ X : ℝ, X₀ ≤ X → P X ≤ X ^ (1/2 + ε)

theorem norm_le_rpow {P : ℝ → ℝ} {δ X₀ : ℝ} (hδ : 0 ≤ δ)
    (hP : ∀ X : ℝ, X₀ ≤ X → P X ≤ X ^ (1/2 + δ))
    {n k : ℕ} (hn : 1 ≤ n) (hk : k ∈ Ico n (n^2)) (hX : X₀ ≤ (n:ℝ)) :
    normDef P n k ≤ (n:ℝ) ^ (3*δ) := by
  obtain ⟨hl,hu⟩ := mem_Ico.mp hk
  have hn0 : (0:ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hn1 : (1:ℝ) ≤ n := by exact_mod_cast hn
  have hkn : (n:ℝ) ≤ k := by exact_mod_cast hl
  have hk0 : (0:ℝ) < k := lt_of_lt_of_le hn0 hkn
  have hku : (k:ℝ) ≤ (n:ℝ)^2 := by exact_mod_cast hu.le
  have hpos : (0:ℝ) < (n:ℝ)*k := mul_pos hn0 hk0
  have hXnk : X₀ ≤ (n:ℝ)*k := hX.trans (by nlinarith)
  have hsq : √((n:ℝ)*k) = ((n:ℝ)*k) ^ (1/2:ℝ) := Real.sqrt_eq_rpow _
  have hpow : ((n:ℝ)*k) ^ (1/2 + δ) = ((n:ℝ)*k) ^ (1/2:ℝ) * ((n:ℝ)*k) ^ δ :=
    Real.rpow_add hpos _ _
  have hcube : ((n:ℝ)*k) ^ δ ≤ (n:ℝ) ^ (3*δ) := by
    have hb : (n:ℝ)*k ≤ (n:ℝ)^(3:ℝ) := by
      rw [show (3:ℝ) = ((3:ℕ):ℝ) by norm_num, Real.rpow_natCast]
      nlinarith
    calc ((n:ℝ)*k) ^ δ ≤ ((n:ℝ)^(3:ℝ)) ^ δ := Real.rpow_le_rpow hpos.le hb hδ
      _ = (n:ℝ) ^ (3*δ) := by rw [← Real.rpow_mul hn0.le]
  have hs0 : 0 < √((n:ℝ)*k) := Real.sqrt_pos.mpr hpos
  unfold normDef
  rw [div_le_iff₀ hs0]
  apply max_le
  · calc P ((n:ℝ)*k) ≤ ((n:ℝ)*k) ^ (1/2 + δ) := hP _ hXnk
      _ = ((n:ℝ)*k) ^ δ * √((n:ℝ)*k) := by rw [hpow, hsq]; ring
      _ ≤ (n:ℝ) ^ (3*δ) * √((n:ℝ)*k) := mul_le_mul_of_nonneg_right hcube hs0.le
  · positivity

theorem critical_of_root {P : ℝ → ℝ} (h : RootBound P) : Critical P := by
  intro ε he N
  obtain ⟨X₀,hX⟩ := h (ε/6) (by linarith)
  obtain ⟨M,hM⟩ := absorb (show 0 < ε/2 by linarith)
  let n := max (max N 2) (max M ⌈X₀⌉₊)
  have hnN : max N 2 ≤ n := le_max_left _ _
  have hnM : M ≤ n := le_trans (le_max_left _ _) (le_max_right _ _)
  have hnX : ⌈X₀⌉₊ ≤ n := le_trans (le_max_right _ _) (le_max_right _ _)
  have hn2 : 2 ≤ n := le_trans (le_max_right _ _) hnN
  have hn0 : (0:ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hXn : X₀ ≤ (n:ℝ) := (Nat.le_ceil X₀).trans (by exact_mod_cast hnX)
  have hlog : 0 ≤ log (n:ℝ) := log_nonneg (by exact_mod_cast (show 1 ≤ n by omega))
  have hcap : 2*log (n:ℝ) ≤ (n:ℝ)^(ε/2) := by linarith [hM n hnM]
  refine ⟨n,hnN,?_⟩
  rw [grid_norm P hn2]
  have hterm : ∀ k ∈ Ico n (n^2), wt k * normDef P n k ≤ wt k * (n:ℝ)^(ε/2) := by
    intro k hk
    have hb := norm_le_rpow (P:=P) (by linarith : (0:ℝ) ≤ ε/6) hX (by omega) hk hXn
    rw [show 3*(ε/6) = ε/2 by ring] at hb
    exact mul_le_mul_of_nonneg_left hb (by unfold wt; positivity)
  calc (∑ k ∈ Ico n (n^2), wt k * normDef P n k)
      ≤ ∑ k ∈ Ico n (n^2), wt k * (n:ℝ)^(ε/2) := sum_le_sum hterm
    _ = (∑ k ∈ Ico n (n^2), wt k) * (n:ℝ)^(ε/2) := by rw [sum_mul]
    _ ≤ (2*log (n:ℝ)) * (n:ℝ)^(ε/2) :=
        mul_le_mul_of_nonneg_right (harmonic hn2) (by positivity)
    _ ≤ (n:ℝ)^(ε/2) * (n:ℝ)^(ε/2) :=
        mul_le_mul_of_nonneg_right hcap (by positivity)
    _ = (n:ℝ)^ε := by rw [← Real.rpow_add hn0, add_halves]


variable {K : Type} [Field K] [NumberField K] [IsGalois ℚ K]

theorem cutoff_small {δ : ℝ} (hδ : 0 < δ) :
    ∃ J : ℕ, 100000 ≤ J ∧ GreenGrid.cutoff J < 1/2 + δ := by
  obtain ⟨m,hm⟩ := exists_nat_gt (51/δ)
  refine ⟨max 100000 m, le_max_left _ _, ?_⟩
  have hJ : (m:ℝ) ≤ (max 100000 m : ℕ) := by exact_mod_cast le_max_right _ _
  have hpos : (0:ℝ) < 2*((max 100000 m : ℕ):ℝ)+100 := by positivity
  unfold GreenGrid.cutoff
  have : 51/(2*((max 100000 m : ℕ):ℝ)+100) < δ := by
    rw [div_lt_iff₀ hpos]
    have := (div_lt_iff₀ hδ).mp hm
    nlinarith
  linarith

theorem rh_of_pairs (h : ∀ J : ℕ, 100000 ≤ J → GreenGrid.Pair K J) : DedekindZetaRH K :=
  FieldTarget.PrimePairs.RelativeERH.from_right fun _ hf z hl _ => by
    obtain ⟨J,hJ,hc⟩ := cutoff_small (show 0 < z.re - 1/2 by linarith)
    exact GreenGrid.clear hJ (h J hJ) hf (by linarith)

/-- Caps at every late J, plus von Koch, give the Blocks target. -/
theorem blocks_of_pairs (vonKoch : DedekindZetaRH K → RootBound (deficit K 0))
    (h : ∀ J : ℕ, 100000 ≤ J → GreenGrid.Pair K J) {D : ℕ → ℕ → ℝ} (hd : Tracks K D) :
    Blocks K D :=
  (blocks_iff K hd).mpr ((large_iff _).mpr (critical_of_root (vonKoch (rh_of_pairs h))))

end ClassChebotarev.CapToBlocks
end

#print axioms ClassChebotarev.CapToBlocks.rh_of_pairs
#print axioms ClassChebotarev.CapToBlocks.blocks_of_pairs
