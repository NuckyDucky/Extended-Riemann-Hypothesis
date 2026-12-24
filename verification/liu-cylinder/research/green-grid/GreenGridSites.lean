import GreenGridApart

/-! Sample each dilation interval with a pair of points at any chosen
separation. An interval open on the left avoids double counting contacts. -/
noncomputable section
namespace GreenGrid.Direct
open Real Filter NumberField Finset FieldTarget FieldTarget.PrimePairs AxisSparse
open OAI.NumberTheory.ExtendedRiemannHypothesis.Primes
open scoped Classical
variable {K : Type} [Field K] [NumberField K] {q : ℕ} {P : ScaleParams}

def ticks (b : ℕ) (c δ a : ℝ) :=
  range (⌊(2*log b - δ - a) / (c-δ)⌋₊ + 1)

def site (b : ℕ) (c δ a : ℝ) (n : ℕ) :=
  -log b + a + (n:ℝ)*(c-δ)

variable {s : Scale q P} {δ a : ℝ}

def pick (s : Scale q P) (δ a : ℝ) (i : ℝ × ℝ) :=
  ⌊(log i.2 - δ + log s.b - a) / (P.c-δ)⌋₊

theorem location (hd : δ < P.c) (ha : a < P.c-δ)
    {i : ℝ × ℝ} (hi : i ∈ s.H.intervals) :
    pick s δ a i ∈ ticks s.b P.c δ a ∧
    log i.1 < site s.b P.c δ a (pick s δ a i) ∧
    site s.b P.c δ a (pick s δ a i) + δ ≤ log i.2 := by
  have hb : 0 < (s.b:ℝ) := by exact_mod_cast s.b_pos
  have l := (s.regH.subset (s.H.interval_subset hi ⟨le_rfl,(s.H.lt i hi).le⟩)).1
  have r := (s.regH.subset (s.H.interval_subset hi ⟨(s.H.lt i hi).le,le_rfl⟩)).2
  have hl : -log s.b ≤ log i.1 := by simpa [one_div] using log_le_log (by positivity) l
  have hr := log_le_log ((s.H.pos i hi).trans (s.H.lt i hi)) r
  have he := sub_pos.mpr hd
  have hw := s.regH.length i hi
  let x := (log i.2 - δ + log s.b - a) / (P.c-δ)
  have hx : 0 ≤ x := div_nonneg (by linarith only [hl,hw,ha]) he.le
  have hu := (le_div_iff₀ he).mp (show (⌊x⌋₊:ℝ) ≤
      (log i.2 - δ + log s.b - a) / (P.c-δ) from Nat.floor_le hx)
  have hv := (div_lt_iff₀ he).mp (show (log i.2 - δ + log s.b - a) / (P.c-δ) <
      (⌊x⌋₊:ℝ) + 1 from Nat.lt_floor_add_one x)
  refine ⟨mem_range.mpr (Nat.lt_succ_of_le (Nat.floor_mono
    (div_le_div_of_nonneg_right (by linarith only [hr]) he.le))),?_⟩
  change log i.1 < -log s.b+a+(⌊x⌋₊:ℝ)*(P.c-δ) ∧
    -log s.b+a+(⌊x⌋₊:ℝ)*(P.c-δ)+δ ≤ log i.2
  constructor <;> linarith only [hw,hu,hv]

theorem distinct (hδ : 0 ≤ δ) (hd : δ < P.c) (ha : a < P.c-δ) :
    Set.InjOn (pick s δ a) (↑s.H.intervals) := by
  intro i hi j hj he
  obtain ⟨_,h₁,h₂⟩ := location hd ha hi
  obtain ⟨_,h₃,h₄⟩ := location hd ha hj
  rw [he] at h₁ h₂
  by_contra hij
  rcases s.H.separated _ hi _ hj hij with h|h
  · linarith only [hδ,h₂,h₃,log_le_log ((s.H.pos i hi).trans (s.H.lt i hi)) h]
  · linarith only [hδ,h₁,h₄,log_le_log ((s.H.pos j hj).trans (s.H.lt j hj)) h]

def hits (b : ℕ) (c δ a : ℝ) (test : ℝ → Prop) :=
  (ticks b c δ a).filter (fun n => test (site b c δ a n))

/-- The test may depend on the entire segment of length δ. -/
theorem frequent_hits (hδ : 0 ≤ δ) (hd : δ < P.c) (ha : a < P.c-δ)
    (test : ℝ → Prop)
    (holds : ∀ y : ℝ, (∀ u ∈ Set.Icc y (y+δ), exp u ∈ s.H.carrier) → test y) :
    P.c * log s.m ≤ ((hits s.b P.c δ a test).card:ℝ) := by
  apply s.regH.le_card.trans
  apply Nat.cast_le.mpr
  change s.H.intervals.card ≤ _
  rw [← card_image_of_injOn (distinct (s := s) hδ hd ha)]
  apply card_le_card
  intro n hn
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hn
  obtain ⟨hn,hl,hr⟩ := location hd ha hi
  refine mem_filter.mpr ⟨hn,holds _ ?_⟩
  intro u hu
  exact s.H.interval_subset hi ⟨(log_le_iff_le_exp (s.H.pos i hi)).mp (hl.le.trans hu.1),
    (le_log_iff_exp_le ((s.H.pos i hi).trans (s.H.lt i hi))).mp (hu.2.trans hr)⟩

#print axioms location
#print axioms distinct
#print axioms frequent_hits
end GreenGrid.Direct
