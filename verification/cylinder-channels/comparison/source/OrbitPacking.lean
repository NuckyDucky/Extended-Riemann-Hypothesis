import OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Scale
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Exact capacity for packing log windows

The band interface and compatibility target follow OpenAI math, Primes/Scale and
Primes/Select/Proof, revision 0a7d702ba75db81ba09de7600adeefcd637588c1,
Apache-2.0. We center an arbitrary feasible number of blocks and determine
the maximum count under both the available length and the regularity constraint.
-/
namespace FieldTarget.OrbitPacking
open Real Finset
open OAI.NumberTheory.ExtendedRiemannHypothesis.Primes

/-- The two unused margins have the same length. The log width is exact even when
two consecutive windows have a common endpoint. -/
theorem fill {A Z L ℓ : ℝ} {P : ℝ → Prop} (hL : 0 < L) (hℓ : 0 < ℓ)
    (n : ℕ) (hfit : n * L ≤ Z - A)
    (hwin : ∀ t, A ≤ t → t + L ≤ Z →
      ∃ x, t ≤ x ∧ x + ℓ ≤ t + L ∧ ∀ u ∈ Set.Icc x (x + ℓ), P u) :
    ∃ H : Band, H.card = n ∧ H.logLength = n * ℓ ∧
      (∀ I ∈ H.intervals, log I.2 - log I.1 = ℓ) ∧
      ∀ s ∈ H.carrier, log s ∈ Set.Icc (A + (Z-A-n*L)/2) (Z - (Z-A-n*L)/2) ∧
        P (log s) := by
  let d := (Z-A-n*L)/2
  have hd : 0 ≤ d := by unfold d; linarith only [hfit]
  let start (i : Fin n) := A + d + i.val * L
  have left (i : Fin n) : A + d ≤ start i := le_add_of_nonneg_right (by positivity)
  have right (i : Fin n) : start i + L ≤ Z - d := by
    have hi : (i.val:ℝ) + 1 ≤ n := by exact_mod_cast i.isLt
    unfold start d
    linarith only [mul_le_mul_of_nonneg_right hi hL.le]
  have blocks (i : Fin n) := hwin (start i)
    ((le_add_of_nonneg_right hd).trans (left i)) ((right i).trans (sub_le_self _ hd))
  choose x hstart hstop hgood using blocks
  let cell (i : Fin n) := (exp (x i), exp (x i + ℓ))
  have sep {i j : Fin n} (hij : i < j) : (cell i).2 ≤ (cell j).1 := by
    have hs : (i.val:ℝ) + 1 ≤ j.val := by exact_mod_cast hij
    apply exp_le_exp.mpr
    refine (hstop i).trans (le_trans ?_ (hstart j))
    unfold start
    linarith only [mul_le_mul_of_nonneg_right hs hL.le]
  have strict (i : Fin n) : (cell i).1 < (cell i).2 :=
    exp_lt_exp.mpr (lt_add_of_pos_right _ hℓ)
  have inj : Function.Injective cell := by
    intro i j he
    by_contra hne
    rcases lt_or_gt_of_ne hne with h | h
    · exact (strict i).not_ge ((sep h).trans_eq (congrArg Prod.fst he.symm))
    · exact (strict j).not_ge ((sep h).trans_eq (congrArg Prod.fst he))
  let H : Band := {
    intervals := Finset.univ.image cell
    pos := by
      intro I hi
      obtain ⟨i,_,rfl⟩ := mem_image.mp hi
      exact exp_pos _
    lt := by
      intro I hi
      obtain ⟨i,_,rfl⟩ := mem_image.mp hi
      exact strict i
    separated := by
      intro I hi J hj hne
      obtain ⟨i,_,rfl⟩ := mem_image.mp hi
      obtain ⟨j,_,rfl⟩ := mem_image.mp hj
      exact (lt_or_gt_of_ne (fun he : i = j => hne (congrArg cell he))).imp sep sep }
  have hc : H.card = n := by
    change (Finset.univ.image cell).card = n
    rw [card_image_of_injective _ inj, card_univ, Fintype.card_fin]
  have hw : ∀ I ∈ H.intervals, log I.2 - log I.1 = ℓ := by
    intro I hi
    obtain ⟨i,_,rfl⟩ := mem_image.mp hi
    simp [cell]
  refine ⟨H,hc,?_,hw,?_⟩
  · unfold Band.logLength
    rw [sum_congr rfl hw, sum_const, nsmul_eq_mul, show H.intervals.card = n from hc]
  · intro s hs
    have hp := H.pos_of_mem hs
    obtain ⟨I,hi,hmem⟩ := H.mem_carrier.mp hs
    obtain ⟨i,_,rfl⟩ := mem_image.mp hi
    have hlo : x i ≤ log s := (le_log_iff_exp_le hp).mpr hmem.1
    have hhi : log s ≤ x i + ℓ := (log_le_iff_le_exp hp).mpr hmem.2
    exact ⟨⟨(left i).trans ((hstart i).trans hlo), hhi.trans ((hstop i).trans (right i))⟩,
      hgood i _ ⟨hlo,hhi⟩⟩

/-- Maximal count subject to the span of the blocks and the RegularH count ceiling. -/
theorem capacity {A Z L ℓ c : ℝ} {P : ℝ → Prop} {b m : ℕ}
    (hL : 0 < L) (hℓ : 0 < ℓ) (hc : 0 < c) (hwidth : c ≤ ℓ)
    (hb : 1 ≤ b) (hm : 0 ≤ log m) (hA : 0 ≤ A) (hZ : Z ≤ log b)
    (hroom : c * log m + 1 ≤ min ((Z-A)/L) (c⁻¹ * log m))
    (hwin : ∀ t, A ≤ t → t + L ≤ Z →
      ∃ x, t ≤ x ∧ x + ℓ ≤ t + L ∧ ∀ u ∈ Set.Icc x (x + ℓ), P u) :
    ∃ H : Band, RegularH b m c H ∧
      (∀ s ∈ H.carrier, log s ∈ Set.Icc 0 (log b) ∧ P (log s)) ∧
      H.card = ⌊min ((Z-A)/L) (c⁻¹ * log m)⌋₊ ∧ H.logLength = H.card * ℓ ∧
      ∀ j : ℕ, j ≤ H.card ↔ (j:ℝ)*L ≤ Z-A ∧ (j:ℝ) ≤ c⁻¹ * log m := by
  let cap := min ((Z-A)/L) (c⁻¹ * log m)
  let n := ⌊cap⌋₊
  have hc0 : 0 ≤ cap := le_trans (add_nonneg (mul_nonneg hc.le hm) zero_le_one) hroom
  have fits (j : ℕ) : j ≤ n ↔ (j:ℝ)*L ≤ Z-A ∧ (j:ℝ) ≤ c⁻¹ * log m := by
    unfold n cap
    rw [Nat.le_floor_iff hc0, le_min_iff, le_div_iff₀ hL]
  obtain ⟨hfit,htop⟩ := (fits n).mp le_rfl
  obtain ⟨H,hcard,hlen,hw,hgood⟩ := fill hL hℓ n hfit hwin
  have good : ∀ s ∈ H.carrier, log s ∈ Set.Icc 0 (log b) ∧ P (log s) := by
    intro s hs
    obtain ⟨⟨hl,hr⟩,hp⟩ := hgood s hs
    exact ⟨⟨by linarith only [hl,hA,hfit],by linarith only [hr,hZ,hfit]⟩,hp⟩
  refine ⟨H,⟨?_,?_,?_,?_⟩,good,hcard,by rw [hcard,hlen],by rw [hcard]; exact fits⟩
  · intro s hs
    have hpos := H.pos_of_mem hs
    have hb' : 1 ≤ (b:ℝ) := by exact_mod_cast hb
    have hb0 := zero_lt_one.trans_le hb'
    obtain ⟨hl,hr⟩ := (good s hs).1
    exact ⟨(div_le_one_of_le₀ hb' hb0.le).trans ((log_nonneg_iff hpos).mp hl),
      (log_le_log_iff hpos hb0).mp hr⟩
  · rw [hcard]
    change c * log m + 1 ≤ cap at hroom
    unfold n
    linarith only [hroom,Nat.lt_floor_add_one cap]
  · rwa [hcard]
  · exact fun I hi => hwidth.trans_eq (hw I hi).symm

/-- Compatibility with the selection step. The floor count is determined by capacity. -/
theorem pack {lo hi L ℓ : ℝ} (hlo : 0 < lo) (hwidth : lo < hi) (hL : 0 < L) (hℓ : 0 < ℓ) :
    ∃ c : ℝ, 0 < c ∧ ∀ (b m : ℕ) (T : ℝ) (P : ℝ → Prop), 1 ≤ b →
      1 / c ≤ log m → log m ≤ T → hi * T ≤ log b →
      (∀ t, lo * T ≤ t → t + L ≤ hi * T →
        ∃ x, t ≤ x ∧ x + ℓ ≤ t + L ∧ ∀ u ∈ Set.Icc x (x + ℓ), P u) →
      ∃ H, RegularH b m c H ∧
        ∀ s ∈ H.carrier, log s ∈ Set.Icc 0 (log b) ∧ P (log s) := by
  let c := min ℓ (min (1/2) ((hi-lo)/(2*L)))
  have hc : 0 < c := by unfold c; positivity
  have half : c ≤ 1/2 := (min_le_right ..).trans (min_le_left ..)
  have rate : c ≤ (hi-lo)/(2*L) := (min_le_right ..).trans (min_le_right ..)
  refine ⟨c,hc,fun b m T P hb hm hmT hZ hwin => ?_⟩
  have hm0 : 0 < log m := lt_of_lt_of_le (by positivity) hm
  have hT := hm0.trans_le hmT
  have hbase : c * log m + 1 ≤ 2*c*log m := by
    linarith only [(div_le_iff₀ hc).mp hm]
  have hroom : c * log m + 1 ≤ min ((hi*T-lo*T)/L) (c⁻¹ * log m) := by
    apply hbase.trans
    refine le_min ?_ (mul_le_mul_of_nonneg_right ?_ hm0.le)
    · apply (le_div_iff₀ hL).mpr
      have he := mul_le_mul_of_nonneg_right ((le_div_iff₀ (by positivity)).mp rate) hT.le
      have ht := mul_le_mul_of_nonneg_left hmT (show 0 ≤ 2*c*L by positivity)
      linarith only [he,ht]
    · exact le_trans (by linarith only [half]) ((one_le_inv₀ hc).mpr (by linarith only [half]))
  obtain ⟨H,hreg,hgood,_⟩ := capacity hL hℓ hc (min_le_left ..) hb hm0.le
    (mul_pos hlo hT).le hZ hroom hwin
  exact ⟨H,hreg,hgood⟩

end FieldTarget.OrbitPacking

#print axioms FieldTarget.OrbitPacking.fill
#print axioms FieldTarget.OrbitPacking.capacity
#print axioms FieldTarget.OrbitPacking.pack
