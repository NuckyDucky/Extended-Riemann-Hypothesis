import GreenLinkedTriangles

/-! A zero-leaf accounting of the whole clipped wave. Each charge is
a square of one signed sum over prime labels. The choice of the binary
partition is unrestricted except that the two child sets are disjoint. -/
noncomputable section
namespace GreenPrimeExchange
open Finset GreenWaveCell GreenPrimeGram GreenLinkedTriangles
open GreenWindowTensor GreenMeanExchange FieldTarget DyadicPrimeWindow
open PrimeHorn PrimeHorn.AllRanks SuperZetaResearch.LiuComparison
open GreenReverseBudget

variable (u v : ℝ) (A B : Finset ℕ)
def vol := ∑ m ∈ A, h u v m * |X m|
def signed := ∑ m ∈ A, h u v m * X m
def exposure (p : ℕ) := ∑ m ∈ A, if p ∈ cellIndices m then h u v m else 0
def rate (p : ℕ) := exposure u v A p / vol u v A
def active := (indices (A ∪ B)).filter (fun p => rate u v A p ≠ rate u v B p)
def pulse := ∑ p ∈ active u v A B,
  (rate u v A p - rate u v B p) * discriminant23PrimeLogWeight p
def step := vol u v A * vol u v B / (vol u v A + vol u v B) * (pulse u v A B)^2
def residual := vol u v A - (signed u v A)^2 / vol u v A

theorem valid : |signed u v A| ≤ vol u v A := by
  unfold signed vol
  refine (abs_sum_le_sum_abs _ _).trans_eq ?_
  exact sum_congr rfl fun m _ => by rw [abs_mul,abs_of_nonneg (h_nonneg u v m)]

theorem read (i j : ℕ → ℝ) {T : Finset ℕ} (ht : A ⊆ T) :
    axis (side (indices T) (prime i j) (exposure u v A)) = signed u v A := by
  rw [signed_sum,signed]
  simp only [exposure,sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun m hm => ?_
  rw [← sum_F T (ht hm),mul_sum]
  refine sum_congr rfl fun p _ => ?_
  change (if p ∈ cellIndices m then h u v m else 0) * discriminant23PrimeLogWeight p = _
  by_cases hp : p ∈ cellIndices m <;> simp [F,hp]

theorem linked (i j : ℕ → ℝ) :
    pulse u v A B = contrast (indices (A ∪ B)) (prime i j)
      (exposure u v A) (exposure u v B) (vol u v A) (vol u v B) := by
  unfold pulse active
  refine sum_subset (filter_subset _ _) ?_
  intro p hp hn
  have he : rate u v A p = rate u v B p := by
    by_contra h
    exact hn (mem_filter.mpr ⟨hp,h⟩)
  rw [he,sub_self,zero_mul]

theorem pulse_eq :
    pulse u v A B = signed u v A / vol u v A - signed u v B / vol u v B := by
  rw [linked u v A B 0 0,normalized,read u v A _ _ subset_union_left,
    read u v B _ _ subset_union_right]

theorem step_nonneg : 0 ≤ step u v A B := by
  have hl := (abs_nonneg _).trans (valid u v A)
  have hr := (abs_nonneg _).trans (valid u v B)
  unfold step
  positivity

theorem merge (hd : Disjoint A B) :
    residual u v (A ∪ B) = residual u v A + residual u v B + step u v A B := by
  rw [residual,show vol u v (A ∪ B) = vol u v A + vol u v B from sum_union hd,
    show signed u v (A ∪ B) = signed u v A + signed u v B from sum_union hd,
    GreenMeanExchange.split (valid u v A) (valid u v B),step,pulse_eq]
  rfl

theorem singleton (m : ℕ) : residual u v {m} = 0 := by
  have he : vol u v {m} = |signed u v {m}| := by
    simp [vol,signed,abs_mul,abs_of_nonneg (h_nonneg u v m)]
  rw [residual,he]
  simpa only [GreenMeanExchange.energy,mul_zero,zero_add] using zero_price_leaf (signed u v {m})

/-- A derivation records a choice of finite binary tree and its total charge.
Neither its leaves nor its internal charges use an area oracle. -/
inductive Bill (u v : ℝ) : Finset ℕ → ℝ → Prop where
  | empty : Bill u v ∅ 0
  | cell (m : ℕ) : Bill u v {m} 0
  | join {A B : Finset ℕ} {x y : ℝ} (hd : Disjoint A B)
      (ha : Bill u v A x) (hb : Bill u v B y) :
      Bill u v (A ∪ B) (x+y+step u v A B)

theorem exists_bill : ∃ e, Bill u v A e := by
  induction A using Finset.induction_on with
  | empty => exact ⟨0,.empty⟩
  | @insert m A hm ih =>
    obtain ⟨e,he⟩ := ih
    rw [← singleton_union]
    exact ⟨_,.join (disjoint_singleton_left.mpr hm) (.cell m) he⟩

theorem evaluate {e : ℝ} (he : Bill u v A e) : e = residual u v A := by
  induction he with
  | empty => simp [residual,vol,signed]
  | cell m => exact (singleton u v m).symm
  | join hd _ _ il ir => rw [merge _ _ _ _ hd,il,ir]

def Full (u v e : ℝ) := Bill u v (s u v) e

theorem exact_fit {e : ℝ} (he : Full u v e) : e = fit u v := by
  rw [GreenBalanceTransfer.fit_eq]
  exact evaluate u v _ he

theorem exact_price (P : PlaceChoices) {e : ℝ} (he : Full u v e)
    (hu : 0 ≤ u) (hv : u ≤ v) :
    mass u v * e = 4 * area P u v * (area P u v + |net u v|) := by
  rw [exact_fit u v he,← (tensor_fit u v).1,tensor_area P hu hv]

theorem threshold (P : PlaceChoices) {e b : ℝ} (he : Full u v e)
    (hu : 0 ≤ u) (hv : u ≤ v) (hb : 0 ≤ b) :
    area P u v ≤ b ↔ mass u v * e ≤ 4*b*(b+|net u v|) := by
  rw [exact_fit u v he,← (tensor_fit u v).1,← not_lt,tensor_test P hu hv hb,not_lt]

theorem band (P : PlaceChoices) {e : ℝ} (he : Full u v e)
    (hu : 0 ≤ u) (hv : u ≤ v) :
    area P u v ≤ e/2 ∧ e/2 ≤ 2*area P u v := by
  rw [exact_fit u v he]
  exact GreenBalanceTransfer.sandwich _ hu hv

theorem cofinal (P : PlaceChoices) :
    CofinalGreenRankArea P ↔
      ∀ κ : ℝ, 0 < κ → κ < 1/2 → ∃ δ > 0, ∀ t : ℝ, ∃ U ≥ t,
        ∃ e, Full U ((1+δ)*U) e ∧ e/2 ≤ Real.exp (κ*U) := by
  rw [fit_iff]
  constructor
  · intro h κ hk hk'
    obtain ⟨δ,hd,H⟩ := h κ hk hk'
    refine ⟨δ,hd,fun t => ?_⟩
    obtain ⟨U,hU,hf⟩ := H t
    obtain ⟨e,he⟩ := exists_bill U ((1+δ)*U) (s U ((1+δ)*U))
    exact ⟨U,hU,e,he,by rw [exact_fit _ _ he]; exact hf⟩
  · intro h κ hk hk'
    obtain ⟨δ,hd,H⟩ := h κ hk hk'
    refine ⟨δ,hd,fun t => ?_⟩
    obtain ⟨U,hU,e,he,hf⟩ := H t
    rw [exact_fit _ _ he] at hf
    exact ⟨U,hU,hf⟩

theorem expensive (P : PlaceChoices) (bad : ¬ CofinalGreenRankArea P) :
    ∃ κ : ℝ, 0 < κ ∧ κ < 1/2 ∧ ∀ δ > 0, ∃ t : ℝ, ∀ U ≥ t,
      ∀ e, Full U ((1+δ)*U) e → 2 * Real.exp (κ*U) < e := by
  rw [cofinal] at bad
  push Not at bad
  obtain ⟨κ,hk,hk',h⟩ := bad
  refine ⟨κ,hk,hk',fun δ hd => ?_⟩
  obtain ⟨t,ht⟩ := h δ hd
  exact ⟨t,fun U hu e he => by linarith only [ht U hu e he]⟩

#print axioms valid
#print axioms read
#print axioms linked
#print axioms pulse_eq
#print axioms step_nonneg
#print axioms merge
#print axioms singleton
#print axioms exists_bill
#print axioms evaluate
#print axioms exact_fit
#print axioms exact_price
#print axioms threshold
#print axioms band
#print axioms cofinal
#print axioms expensive
end GreenPrimeExchange
