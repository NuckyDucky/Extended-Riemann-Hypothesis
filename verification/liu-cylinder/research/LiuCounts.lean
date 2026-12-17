import DedekindFiniteStripCounts

/-! A single count for the W and N tests of Liu, Theorem 32.2, p. 129.
Use the original finite-strip definitions for the *unshifted* variable s.
The field identification, endpoint signs and upper count remain inputs. -/
namespace FieldTarget.LiuCounts
open Finset
noncomputable section

abbrev total (F : NonzeroEntireFunction) (T : ℝ) :=
  F.stripZeroCount T (fun _ => True)

private theorem counted {ι : Type} [Fintype ι] (F : NonzeroEntireFunction) (T : ℝ)
    (z : ι → ℂ) (hi : Function.Injective z) (hz : ∀ i, z i ∈ F.stripZeros T) :
    Fintype.card ι ≤ total F T ∧
      (total F T ≤ Fintype.card ι →
        (∀ w, w ∈ F.stripZeros T ↔ ∃ i, z i = w) ∧
        ∀ w ∈ F.stripZeros T, analyticOrderNatAt F.toFun w = 1) := by
  classical
  let S := F.stripZeros T
  let m := analyticOrderNatAt F.toFun
  have hsub : univ.image z ⊆ S := by
    intro w hw
    obtain ⟨i, _, rfl⟩ := mem_image.mp hw
    exact hz i
  have hcard : (univ.image z).card = Fintype.card ι := by
    rw [card_image_of_injective _ hi, card_univ]
  have hpos (w) (hw : w ∈ S) : (1 : ℕ) ≤ m w :=
    Nat.pos_iff_ne_zero.mpr fun h =>
      ((F.orderNat_eq_zero_iff w).mp h) ((F.mem_stripZeros T w).mp hw).2.2.2
  have hsum : (∑ _w ∈ S, (1 : ℕ)) = S.card := by simp
  have htot : total F T = ∑ w ∈ S, m w := by
    simp only [total, NonzeroEntireFunction.stripZeroCount, filter_true, S, m]
  have h₁ := card_le_card hsub
  have h₂ : S.card ≤ total F T := by rw [← hsum, htot]; exact sum_le_sum hpos
  refine ⟨hcard.symm.le.trans (h₁.trans h₂), fun h => ?_⟩
  have heq := eq_of_subset_of_card_le hsub (h₂.trans (h.trans hcard.symm.le))
  have hs := h₂.antisymm (h.trans (hcard.symm.le.trans h₁))
  refine ⟨fun w => ?_, fun w hw => ?_⟩
  · change w ∈ S ↔ _
    rw [← heq]
    simp
  · exact ((sum_eq_sum_iff_of_le hpos).mp (hsum.trans (hs.trans htot)) w hw).symm

abbrev Box := ℕ × ℕ
def bracket (a r : ℕ) : Box := (a - r, a + r)

/-- The two early W tests and rows 4, 5, 8, 10, 13 and 15 of (48). -/
def wBoxes : Fin 8 → Box :=
  ![(239000000,240000000), (240000000,375000000),
    bracket 557936563 5000, bracket 872044615 50000, bracket 1006432330 50000,
    bracket 1211724730 1000000, bracket 1309771610 1000000, bracket 1446559900 1000000]

/-- Rows 1, 3, 6, 7, 11 and 14 of (48). -/
def nBoxes : Fin 6 → Box :=
  ![bracket 461445662 5000, bracket 508778826 5000, bracket 904745971 50000,
    bracket 987613031 50000, bracket 1261663090 1000000, bracket 1376188970 1000000]

variable {k : ℕ}
abbrev Ordered (b : Fin k → Box) :=
  (∀ i, (b i).1 < (b i).2 ∧ (b i).2 ≤ 1600000000) ∧
  ∀ i j, i < j → (b i).2 ≤ (b j).1

theorem boxes : Ordered wBoxes ∧ Ordered nBoxes ∧
    ∀ i j, (wBoxes i).2 ≤ (nBoxes j).1 ∨ (nBoxes j).2 ≤ (wBoxes i).1 := by
  decide +kernel

def tick (a : ℕ) : ℝ := a / 1000000000
abbrev height : ℝ := 8 / 5
def point (t : ℝ) : ℂ := ⟨1/2,t⟩
def paired (t : Fin k → ℝ) (p : Bool × Fin k) : ℂ :=
  point (if p.1 then t p.2 else -t p.2)

/-- A continuous signed reading on the line, with zero transfer and reflection.
It may be scaled by any nonvanishing real completion factor. -/
def Signs (F : NonzeroEntireFunction) (b : Fin k → Box) : Prop :=
  ∃ r : ℝ → ℝ, Continuous r ∧
    (∀ t, 0 < t → t ≤ height → r t = 0 → F (point t) = 0 ∧ F (point (-t)) = 0) ∧
    ∀ i, r (tick (b i).1) * r (tick (b i).2) < 0

/-- The displayed brackets account for *all* zeros and all are simple. -/
def Exhausts (F : NonzeroEntireFunction) (b : Fin k → Box) : Prop :=
  (∃ t : Fin k → ℝ, (∀ i, t i ∈ Set.Ioo (tick (b i).1) (tick (b i).2)) ∧
    ∀ w, w ∈ F.stripZeros height ↔ ∃ p, paired t p = w) ∧
  ∀ w ∈ F.stripZeros height, analyticOrderNatAt F.toFun w = 1

private theorem tick_strict : StrictMono tick := by
  intro a b hab
  exact div_lt_div_of_pos_right (Nat.cast_lt.mpr hab) (by norm_num)

theorem from_signs {F : NonzeroEntireFunction} {b : Fin k → Box}
    (hb : Ordered b) (hs : Signs F b) :
    2*k ≤ total F height ∧ (total F height ≤ 2*k → Exhausts F b) := by
  obtain ⟨r, hr, hlink, hopp⟩ := hs
  have roots (i : Fin k) : ∃ t ∈ Set.Ioo (tick (b i).1) (tick (b i).2), r t = 0 := by
    have hle := (tick_strict (hb.1 i).1).le
    rcases mul_neg_iff.mp (hopp i) with h | h
    · exact intermediate_value_Ioo' hle hr.continuousOn ⟨h.2, h.1⟩
    · exact intermediate_value_Ioo hle hr.continuousOn ⟨h.1, h.2⟩
  choose t ht hz using roots
  have hp (i) : 0 < t i := lt_of_le_of_lt (by unfold tick; positivity) (ht i).1
  have hu (i) : t i ≤ height := by
    refine (ht i).2.le.trans ((tick_strict.monotone (hb.1 i).2).trans ?_)
    norm_num [height,tick]
  have hm : StrictMono t := fun i j hij =>
    (ht i).2.trans_le ((tick_strict.monotone (hb.2 i j hij)).trans (ht j).1.le)
  have ha (p : Bool × Fin k) : |(paired t p).im| = t p.2 := by
    rcases p with ⟨_ | _, i⟩ <;> simp [paired,point,abs_of_pos (hp i)]
  have hi : Function.Injective (paired t) := by
    rintro ⟨s,i⟩ ⟨u,j⟩ h
    have hidx := hm.injective ((ha (s,i)).symm.trans ((congrArg (fun w : ℂ => |w.im|) h).trans (ha (u,j))))
    change i = j at hidx
    subst j
    cases s <;> cases u <;> first | rfl | (simp [paired,point] at h; linarith [hp i])
  have hall (p : Bool × Fin k) : paired t p ∈ F.stripZeros height := by
    refine (F.mem_stripZeros _ _).mpr ⟨by norm_num [paired, point],
      by norm_num [paired,point], (ha p).le.trans (hu p.2), ?_⟩
    have h := hlink _ (hp p.2) (hu p.2) (hz p.2)
    unfold paired
    split <;> first | exact h.1 | exact h.2
  have hc := counted F height (paired t) hi hall
  rw [Fintype.card_prod, Fintype.card_bool, Fintype.card_fin] at hc
  exact ⟨hc.1, fun h => ⟨⟨t, ht, (hc.2 h).1⟩, (hc.2 h).2⟩⟩

/-- The analytic input is a local multiplicity identity on the same strip.
For Liu's example this is the identification of the C₅-fixed field with
the product of the rational, W and N factors. No identification is inferred
merely from the degree of K. -/
def OrderSplit (K : Type) [Field K] [NumberField K] (W N : NonzeroEntireFunction) : Prop :=
  ∀ w : ℂ, 0 < w.re → w.re < 1 → |w.im| ≤ height →
    analyticOrderNatAt (mixedThetaContinuation K) w =
      analyticOrderNatAt (mixedThetaContinuation ℚ) w +
      analyticOrderNatAt W.toFun w + analyticOrderNatAt N.toFun w

variable {K : Type} [Field K] [NumberField K] {W N : NonzeroEntireFunction}
abbrev fieldCount (K : Type) [Field K] [NumberField K] :=
  total (mixedThetaCountingFunction K) height

theorem split_count (ho : OrderSplit K W N) :
    fieldCount K = fieldCount ℚ + total W height + total N height := by
  classical
  let A := mixedThetaCountingFunction K
  let Q := mixedThetaCountingFunction ℚ
  let S := (A.stripZeros height ∪ Q.stripZeros height) ∪ (W.stripZeros height ∪ N.stripZeros height)
  have region (w) (hw : w ∈ S) : 0 < w.re ∧ w.re < 1 ∧ |w.im| ≤ height := by
    simp only [S, mem_union, NonzeroEntireFunction.mem_stripZeros] at hw
    rcases hw with ((h|h)|(h|h)) <;> exact ⟨h.1,h.2.1,h.2.2.1⟩
  have extend (F : NonzeroEntireFunction) (hF : F.stripZeros height ⊆ S) :
      total F height = ∑ w ∈ S, analyticOrderNatAt F.toFun w := by
    simp only [total, NonzeroEntireFunction.stripZeroCount, filter_true]
    apply sum_subset hF
    intro w hw hn
    obtain ⟨hl, hr, hi⟩ := region w hw
    exact (F.orderNat_eq_zero_iff w).mpr fun hz =>
      hn ((F.mem_stripZeros _ _).mpr ⟨hl,hr,hi,hz⟩)
  change total A height = total Q height + total W height + total N height
  rw [extend A (subset_union_left.trans subset_union_left),
    extend Q (subset_union_right.trans subset_union_left),
    extend W (subset_union_left.trans subset_union_right),
    extend N (subset_union_right.trans subset_union_right), ← sum_add_distrib, ← sum_add_distrib]
  apply sum_congr rfl
  intro w hw
  obtain ⟨hl,hr,hi⟩ := region w hw
  change analyticOrderNatAt (mixedThetaEntireReading K) w =
    analyticOrderNatAt (mixedThetaEntireReading ℚ) w + _ + _
  rw [mixedThetaEntireReading_orderNat_eq_continuation K hl hr,
    mixedThetaEntireReading_orderNat_eq_continuation ℚ hl hr, ho w hl hr hi]

/-- A relative upper bound is equivalent to the two counts given the signs.
The absolute version additionally reveals the rational count. -/
theorem one_count (ho : OrderSplit K W N) (hw : Signs W wBoxes) (hn : Signs N nBoxes) :
    (fieldCount K ≤ fieldCount ℚ + 28 ↔ total W height = 16 ∧ total N height = 12) ∧
    (fieldCount K ≤ 28 ↔ fieldCount ℚ = 0 ∧ total W height = 16 ∧ total N height = 12) ∧
    (fieldCount K ≤ fieldCount ℚ + 28 → Exhausts W wBoxes ∧ Exhausts N nBoxes) := by
  obtain ⟨hW, ew⟩ := from_signs boxes.1 hw
  obtain ⟨hN, en⟩ := from_signs boxes.2.1 hn
  rw [split_count ho]
  refine ⟨by omega, by omega, fun h => ⟨ew (by omega), en (by omega)⟩⟩

theorem absolute_iff (ho : OrderSplit K W N) (hw : Signs W wBoxes) (hn : Signs N nBoxes)
    (hq : ∀ w : ℂ, 0 < w.re → w.re < 1 → |w.im| ≤ height → mixedThetaContinuation ℚ w ≠ 0) :
    fieldCount K ≤ 28 ↔ total W height = 16 ∧ total N height = 12 := by
  have hzero : fieldCount ℚ = 0 := by
    apply NonzeroEntireFunction.stripZeroCount_eq_zero_of_no_selection
    intro w hw _
    obtain ⟨hl, hr, hi, hz⟩ := ((mixedThetaCountingFunction ℚ).mem_stripZeros _ _).mp hw
    exact hq w hl hr hi ((mixedThetaEntireReading_zero_iff ℚ w hl hr).mp hz)
  rw [(one_count ho hw hn).2.1, and_iff_right hzero]

#print axioms boxes
#print axioms from_signs
#print axioms split_count
#print axioms one_count
#print axioms absolute_iff

end
end FieldTarget.LiuCounts
