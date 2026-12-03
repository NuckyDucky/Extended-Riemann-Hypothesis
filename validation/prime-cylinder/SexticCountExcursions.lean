import SexticGroupCriterion

namespace PrimeHorn.Triples
noncomputable section
open Filter Finset FieldTarget
open SuperZetaResearch.LiuComparison
open ArtinPrimitiveRootsConjecture
open private absorb_linear from SexticGroupCriterion

/-- Only integers that can enter a dyadic slice of this window are counted. -/
def windowIndices (U V : ℝ) : Finset ℕ :=
  (range ⌈Real.exp V⌉₊).filter (fun n => Real.exp U/2 ≤ (n:ℝ))

def windowCount (P : PlaceChoices) (U V : ℝ) := groupPrefix P (windowIndices U V)

/-- The count is constant beyond the last possible integer of the window. -/
theorem windowCount_clip (P : PlaceChoices) (U V : ℝ) (n : ℕ) :
    windowCount P U V (min n ⌈Real.exp V⌉₊) = windowCount P U V n := by
  unfold windowCount groupPrefix
  congr 1
  apply filter_congr
  intro p hp
  have h := mem_range.mp (mem_filter.mp hp).1
  change (p < min n ⌈Real.exp V⌉₊) ↔ p < n
  simp only [lt_min_iff, h, and_true]

def runningMax (f : ℕ → ℝ) : ℕ → ℝ
  | 0 => f 0
  | n+1 => max (runningMax f n) (f (n+1))

private theorem max_attained (f : ℕ → ℝ) (n : ℕ) :
    ∃ i ≤ n, runningMax f n = f i := by
  induction n with
  | zero => exact ⟨0,le_rfl,rfl⟩
  | succ n ih =>
    obtain ⟨i,hi,e⟩ := ih
    rcases le_total (runningMax f n) (f (n+1)) with h | h
    · exact ⟨n+1,le_rfl,max_eq_right h⟩
    · exact ⟨i,by omega,(max_eq_left h).trans e⟩

private theorem below_max (f : ℕ → ℝ) (n : ℕ) : f n ≤ runningMax f n := by
  cases n with
  | zero => rfl
  | succ n => exact le_max_right _ _

private theorem le_runningMax_of_le (f : ℕ → ℝ) {i j : ℕ} (h : i ≤ j) :
    f i ≤ runningMax f j := by
  induction j with
  | zero =>
    have hi : i = 0 := by omega
    subst i
    exact le_rfl
  | succ j ih =>
    by_cases hi : i = j+1
    · subst i; exact below_max f (j+1)
    · exact (ih (by omega)).trans (le_max_left _ _)

/-- Largest signed drop from an earlier count among the first N steps.
Choosing -1 measures the largest rise. Equal endpoints allow a zero move. -/
def maxExcursion (F : ℕ → ℝ) (e : ℝ) (N : ℕ) :=
  runningMax (fun j => runningMax (fun i => e*F i) j - e*F j) N

theorem maxExcursion_bounds (F : ℕ → ℝ) (e : ℝ) {i j N : ℕ} (hij : i ≤ j) (hj : j ≤ N) :
    e*(F i-F j) ≤ maxExcursion F e N := by
  rw [mul_sub]
  exact (sub_le_sub_right (le_runningMax_of_le (fun k => e*F k) hij) _).trans
    (le_runningMax_of_le (fun k => runningMax (fun l => e*F l) k - e*F k) hj)

theorem maxExcursion_attained (F : ℕ → ℝ) (e : ℝ) (N : ℕ) :
    ∃ i j : ℕ, i ≤ j ∧ j ≤ N ∧ maxExcursion F e N = e*(F i-F j) := by
  obtain ⟨j,hj,eqj⟩ := max_attained (fun k => runningMax (fun l => e*F l) k - e*F k) N
  obtain ⟨i,hi,eqi⟩ := max_attained (fun l => e*F l) j
  refine ⟨i,j,hi,hj,?_⟩
  calc maxExcursion F e N = runningMax (fun l => e*F l) j - e*F j := eqj
       _ = _ := by rw [eqi,mul_sub]

/-- A single sign e=+1 bounds every drop from an earlier level; e=-1
bounds every rise. The chosen sign is the same on the whole window. -/
def ExcursionAtMost (F : ℕ → ℝ) (e D : ℝ) : Prop :=
  ∀ i j : ℕ, i ≤ j → e*(F i-F j) ≤ D

/-- Reflect the actual count at its running high or low. What is left over
has one sign. No grouping, disjointness or prior selection is assumed. -/
theorem actual_excursion_bound (P : PlaceChoices) (U δ e D : ℝ) (hd : 0 ≤ δ) (hU : 0 ≤ U)
    (esign : e=1 ∨ e= -1) (run : ExcursionAtMost (windowCount P U ((1+δ)*U)) e D) :
    sexticSmallerDiskVolume δ U ≤ 4*D*(U+2)*Real.exp (-(1/2:ℝ)*U) := by
  let V := (1+δ)*U
  let F := windowCount P U V
  let H := runningMax (fun n => e*F n)
  let T := fun n => F n-e*(H n-D/2)
  have esq : e*e = 1 := by rcases esign with h | h <;> simp [h]
  have Dpos : 0 ≤ D := by simpa using run 0 0 le_rfl
  have hb (n : ℕ) : |T n| ≤ D/2 := by
    obtain ⟨i,hi,eqn⟩ := max_attained (fun k => e*F k) n
    change H n = e*F i at eqn
    have low := below_max (fun k => e*F k) n
    change e*F n ≤ H n at low
    have high := run i n hi
    change e*(F i-F n) ≤ D at high
    rcases esign with h | h <;> rw [h] at eqn low high <;>
      dsimp only [T] <;> rw [h] <;> apply abs_le.mpr <;> constructor <;> linarith
  have residual : remainingVolume T δ U = 0 := by
    apply remaining_zero_of_signed_weights
    refine ⟨e,esign,fun p hl hr => ?_⟩
    have incl : p ∈ windowIndices U V := mem_filter.mpr ⟨mem_range.mpr (Nat.lt_ceil.mpr hr),hl⟩
    have step : F (p+1)-F p = signedPrimeCoefficient P p := by
      dsimp only [F,windowCount]
      rw [groupPrefix_step,ite_eq_left incl]
    have inc : H p ≤ H (p+1) := le_max_left _ _
    rw [← signedPrimeCoefficient_mul_log P, ← step]
    dsimp only [logStep,T]
    calc 0 ≤ (H (p+1)-H p)*Real.log p := mul_nonneg (sub_nonneg.mpr inc) (Real.log_natCast_nonneg p)
         _ = _ := by linear_combination -(H (p+1)-H p)*Real.log p*esq
  have bound := remaining_window_bound T (by linarith : 0 ≤ D/2) hb δ U hd hU
  rw [residual,zero_sub,abs_neg] at bound
  exact (le_abs_self _).trans (bound.trans_eq (by ring))

/-- The actual finite prime list gives its own unconditional upper bound.
The two extrema are attained at ordered pairs of positions in that list. -/
theorem actual_volume_closed_form (P : PlaceChoices) (U δ : ℝ) (hd : 0 ≤ δ) (hU : 0 ≤ U) :
    let V := (1+δ)*U
    let F := windowCount P U V
    let N := ⌈Real.exp V⌉₊
    sexticSmallerDiskVolume δ U ≤ 4*min (maxExcursion F 1 N) (maxExcursion F (-1) N)*
      (U+2)*Real.exp (-(1/2:ℝ)*U) := by
  let V := (1+δ)*U
  let F := windowCount P U V
  let N := ⌈Real.exp V⌉₊
  change sexticSmallerDiskVolume δ U ≤ 4*min (maxExcursion F 1 N) (maxExcursion F (-1) N)*
    (U+2)*Real.exp (-(1/2:ℝ)*U)
  have bound (e : ℝ) (he : e=1 ∨ e= -1) : sexticSmallerDiskVolume δ U ≤
      4*maxExcursion F e N*(U+2)*Real.exp (-(1/2:ℝ)*U) := by
    apply actual_excursion_bound P U δ e _ hd hU he
    intro i j hij
    have hh := maxExcursion_bounds F e (min_le_min hij (le_refl N)) (min_le_right j N)
    simpa only [F,N,windowCount_clip] using hh
  rcases le_total (maxExcursion F 1 N) (maxExcursion F (-1) N) with h | h
  · rw [min_eq_left h]; exact bound 1 (Or.inl rfl)
  · rw [min_eq_right h]; exact bound (-1) (Or.inr rfl)

/-- A directly computable sufficient condition for the actual sextic. The
choice of measuring rises or drops may change between windows. -/
def CofinalExcursions (P : PlaceChoices) : Prop :=
  ∀ ε : ℝ, 0 < ε → ε < 1/2 → ∃ δ > 0, ∀ t : ℝ, ∃ U ≥ t,
    ∃ e : ℝ, (e=1 ∨ e= -1) ∧
      ExcursionAtMost (windowCount P U ((1+δ)*U)) e (Real.exp ((1/2+ε)*U))

theorem sexticRH_of_excursions (P : PlaceChoices) (h : CofinalExcursions P) :
    DedekindZetaRH Discriminant23GaloisField := by
  apply sextic_rh_of_cofinal_volumes ((compactDirichlet_premise_eq ▸ publishedDirichletOnFieldPin) 23)
  intro κ hk hk'
  have half : 0 < κ/2 := by linarith
  obtain ⟨δ,hd,good⟩ := h (κ/2) half (by linarith)
  obtain ⟨start,hs⟩ := eventually_atTop.1 (absorb_linear half)
  refine ⟨δ,hd,fun t => ?_⟩
  obtain ⟨U,hu,e,he,run⟩ := good (max (max t start) 0)
  have top := (le_max_left (max t start) _).trans hu
  have pos := (le_max_right (max t start) _).trans hu
  have small := hs U ((le_max_right t _).trans top)
  refine ⟨U,(le_max_left t _).trans top,?_⟩
  refine (actual_excursion_bound P U δ e _ hd.le pos he run).trans ?_
  calc _ = 4*(U+2)*(Real.exp ((1/2+κ/2)*U)*Real.exp (-(1/2:ℝ)*U)) := by ring
       _ = 4*(U+2)*Real.exp ((κ/2)*U) := by rw [← Real.exp_add]; congr 2; ring
       _ ≤ Real.exp ((κ/2)*U)*Real.exp ((κ/2)*U) := mul_le_mul_of_nonneg_right small (Real.exp_pos _).le
       _ = _ := by rw [← Real.exp_add]; congr 1; ring

/-- On every sufficiently late window, an off-line zero forces both a
chronological rise and a chronological drop larger than the same power. -/
theorem off_line_forces_rise_and_drop (P : PlaceChoices) (hoff : ¬DedekindZetaRH Discriminant23GaloisField) :
    ∃ ε : ℝ, 0 < ε ∧ ε < 1/2 ∧ ∀ δ > 0, ∃ t : ℝ, ∀ U ≥ t,
      let F := windowCount P U ((1+δ)*U)
      let B := Real.exp ((1/2+ε)*U)
      (∃ i j : ℕ, i ≤ j ∧ B < F i-F j) ∧ (∃ k l : ℕ, k ≤ l ∧ B < F l-F k) := by
  classical
  have bad : ¬CofinalExcursions P := fun h => hoff (sexticRH_of_excursions P h)
  unfold CofinalExcursions ExcursionAtMost at bad
  push Not at bad
  obtain ⟨ε,hε,hhalf,h⟩ := bad
  refine ⟨ε,hε,hhalf,fun δ hd => ?_⟩
  obtain ⟨t,ht⟩ := h δ hd
  refine ⟨t,fun U hu => ?_⟩
  obtain ⟨i,j,hij,drop⟩ := ht U hu 1 (Or.inl rfl)
  obtain ⟨k,l,hkl,rise⟩ := ht U hu (-1) (Or.inr rfl)
  exact ⟨⟨i,j,hij,by simpa using drop⟩,⟨k,l,hkl,by simpa using rise⟩⟩
end
end PrimeHorn.Triples
#print axioms PrimeHorn.Triples.actual_excursion_bound
#print axioms PrimeHorn.Triples.maxExcursion_attained
#print axioms PrimeHorn.Triples.actual_volume_closed_form
#print axioms PrimeHorn.Triples.sexticRH_of_excursions
#print axioms PrimeHorn.Triples.off_line_forces_rise_and_drop
