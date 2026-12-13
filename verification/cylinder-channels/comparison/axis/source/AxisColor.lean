import AxisColorCells
import AxisColorPick

/-!
# One colour throughout a regular band

The number of colours, degree rate and window parameters fix a single
regularity constant. The input polynomials may change at every scale.
This uses the project's log-window construction in OrbitPacking.fill
and the band interface in OpenAI math, Primes/Scale.lean, revision
0a7d702ba75db81ba09de7600adeefcd637588c1, Apache-2.0.
-/
namespace FieldTarget.AxisColor
open Real Finset
open OAI.NumberTheory.ExtendedRiemannHypothesis.Primes
open scoped Classical

theorem pack (G : Type) [Fintype G] [Nonempty G] {lo hi L ℓ C : ℝ}
    (hlo : 0 < lo) (hwidth : lo < hi) (hL : 0 < L) (hℓ : 0 < ℓ) (hC : 0 < C) :
    ∃ c : ℝ, 0 < c ∧ ∀ (b m : ℕ) (T : ℝ) (Q : G → Polynomial ℝ),
      1 ≤ b → 1/c ≤ log m → log m ≤ T → hi*T ≤ log b →
      (∀ g, ((Q g).natDegree:ℝ) ≤ C*T) →
      (∀ t, lo*T ≤ t → t+L ≤ hi*T → ∃ x, t ≤ x ∧ x+ℓ ≤ t+L ∧
        ∀ u ∈ Set.Icc x (x+ℓ), ∃ g, 0 < (Q g).eval u) →
      ∃ g H, RegularH b m c H ∧ ∀ s ∈ H.carrier,
        log s ∈ Set.Icc (lo*T) (hi*T) ∧ 0 < (Q g).eval (log s) := by
  let r := (hi-lo)/L
  have hr : 0 < r := div_pos (sub_pos.mpr hwidth) hL
  obtain ⟨M,hM⟩ := exists_nat_gt (2 * (Fintype.card G:ℝ) * (1+C) / r)
  have hM0 : (0:ℝ) < M := lt_of_le_of_lt (by positivity) hM
  let w := ℓ / (2*M)
  let c := min w (min (1/2) (r/2))
  have hw : 0 < w := by unfold w; positivity
  have hc : 0 < c := by unfold c; positivity
  have hc1 : c ≤ 1/2 := (min_le_right ..).trans (min_le_left ..)
  have hc2 : c ≤ r/2 := (min_le_right ..).trans (min_le_right ..)
  refine ⟨c,hc,fun b m T Q hb hm hT hmax hdeg hwin => ?_⟩
  have hm0 : 0 < log m := lt_of_lt_of_le (by positivity) hm
  have hT0 := hm0.trans_le hT
  let n := ⌊r*T⌋₊
  let k := ⌈c*log m⌉₊
  let D := ⌊C*T⌋₊
  have hbase : 1 ≤ c * log m := by
    linarith only [(div_le_iff₀ hc).mp hm]
  have hk : (k:ℝ) ≤ log m := by
    have h : (k:ℝ) < c*log m + 1 := Nat.ceil_lt_add_one (by positivity)
    linarith only [h,hbase,mul_le_mul_of_nonneg_right hc1 hm0.le]
  have hn : r*T/2 ≤ n := by
    have h : r*T < (n:ℝ) + 1 := Nat.lt_floor_add_one _
    linarith only [h,hbase,mul_le_mul_of_nonneg_right hc2 hm0.le,
      mul_le_mul_of_nonneg_left hT hr.le]
  have hfit : (n:ℝ)*L ≤ hi*T-lo*T := by
    refine (mul_le_mul_of_nonneg_right (Nat.floor_le (mul_pos hr hT0).le) hL.le).trans ?_
    unfold r
    rw [div_mul_eq_mul_div,div_mul_cancel₀ _ hL.ne',sub_mul]
  have hcard : Fintype.card G * (k + D) ≤ n * M := by
    have hs : (k:ℝ) + D ≤ (1+C)*T := by
      have hD : (D:ℝ) ≤ C*T := Nat.floor_le (mul_pos hC hT0).le
      linarith only [hk,hT,hD]
    have h : (Fintype.card G:ℝ) * ((k:ℝ) + D) ≤ (n:ℝ) * M := by
      refine (mul_le_mul_of_nonneg_left hs (Nat.cast_nonneg _)).trans ?_
      linarith only [mul_le_mul_of_nonneg_right ((div_lt_iff₀ hr).mp hM).le hT0.le,
        mul_le_mul_of_nonneg_right hn hM0.le]
    exact_mod_cast h
  obtain ⟨B,hcount,_,hwidthB,hgood⟩ :=
    OrbitPacking.fill (P := fun u => ∃ g, 0 < (Q g).eval u) hL hℓ n hfit hwin
  obtain ⟨x,hsep,hsub⟩ := divide B hw M (fun I hi => by
    rw [hwidthB I hi]
    unfold w
    apply le_of_eq
    rw [← mul_assoc,mul_comm (M:ℝ),mul_div_cancel₀ _ (by positivity)])
  have good (i : B.intervals × Fin M) (u : ℝ) (hu : u ∈ Set.Icc (x i) (x i+w)) :
      u ∈ Set.Icc (lo*T) (hi*T) ∧ ∃ g, 0 < (Q g).eval u := by
    have hv := hgood _ (hsub i u hu)
    rw [log_exp] at hv
    exact ⟨⟨by linarith only [hfit,hv.1.1],by linarith only [hfit,hv.1.2]⟩,hv.2⟩
  have hbudget : Fintype.card G * (k + D) ≤ Fintype.card (B.intervals × Fin M) := by
    rw [Fintype.card_prod,Fintype.card_fin,Fintype.card_coe,show B.intervals.card = n from hcount]
    exact hcard
  obtain ⟨g,S,hS,hpoly⟩ := pick x (fun i => x i + w) Q hsep
    (fun i => (good i _ ⟨le_rfl,le_add_of_nonneg_right hw.le⟩).2)
    (fun g => Nat.le_floor (hdeg g)) hbudget
  refine ⟨g,assemble S x hc (min_le_left ..) hb ?_ ?_ hsep
    (fun u => u ∈ Set.Icc (lo*T) (hi*T) ∧ 0 < (Q g).eval u) ?_⟩
  · rw [hS]
    exact Nat.le_ceil _
  · rw [hS]
    exact hk.trans (le_mul_of_one_le_left hm0.le ((one_le_inv₀ hc).mpr (by linarith only [hc1])))
  · intro i hi u hu
    have hg := (good i u hu).1
    exact ⟨⟨(mul_pos hlo hT0).le.trans hg.1,hg.2.trans hmax⟩,hg,hpoly i hi u hu⟩

end FieldTarget.AxisColor

#print axioms FieldTarget.AxisColor.pack
