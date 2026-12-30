import GreenWordBridge

/-! Fix the observation residue at one. Vary the modulus across one dyadic
block. Retain the same signed prime wave under every observation. -/
noncomputable section
namespace GreenInsideOut
open Finset PrimeHorn PrimeHorn.AllRanks FieldTarget GreenWaveCell GreenRankCarry
open GreenWindowTensor GreenPreviousSigns GreenSparseRead GreenWordBudget
open GreenSquareSampling (stride positive)
open GreenSparseCylinder (grid grid_age)
open GreenSampleDrift (sample)

def clock (q : ℕ) : ℕ → ℕ
  | 0 => 0
  | k+1 => k - k%q + 1

def moduli (u : ℝ) := Ioc (stride u) (2 * stride u)
def allowance : ℝ := 18 * Real.log 4

theorem count (u : ℝ) : (moduli u).card = stride u := by
  rw [moduli,Nat.card_Ioc]
  omega

theorem clock_le (q k : ℕ) : clock q k ≤ k := by
  cases k <;> simp [clock]

theorem age {q : ℕ} (hq : 0 < q) (k : ℕ) : k+1-clock q k ≤ q := by
  cases k with
  | zero => simp [clock]; omega
  | succ k =>
    rw [clock]
    have h := Nat.mod_lt k hq
    omega

theorem one {q k : ℕ} (hk : 0 < k) :
    0 < clock q k ∧ q ∣ (clock q k - 1) := by
  cases k with
  | zero => omega
  | succ k =>
    rw [clock,Nat.add_sub_cancel]
    exact ⟨by omega, ⟨k/q,by have := Nat.mod_add_div k q; omega⟩⟩

theorem sampled_times {u v : ℝ} (hu : 0 ≤ u) {q j : ℕ}
    (hj : j ∈ times (clock q) u v) : 0 < j ∧ q ∣ (j-1) := by
  obtain ⟨k,hk,rfl⟩ := mem_image.mp hj
  exact one (lt_of_lt_of_le (Nat.le_floor (by simpa using Real.one_le_exp hu)) (mem_Ico.mp hk).1)

theorem limit {u : ℝ} (hu : 0 ≤ u) : fee (2 * stride u) u ≤ allowance := by
  have he : fee (2 * stride u) u = 2 * fee (stride u) u := by
    unfold fee
    push_cast
    ring
  rw [allowance,he]
  linarith only [fixed hu]

theorem in_word {q : ℕ} {u : ℝ} (hq : q ∈ moduli u) (k : ℕ) :
    clock q k ∈ GreenWordCore.span (2 * stride u) k := by
  obtain ⟨hl,hr⟩ := mem_Ioc.mp hq
  have ha := (age ((positive u).trans hl) k).trans hr
  have hc := clock_le q k
  exact mem_Icc.mpr ⟨by omega,by omega⟩

variable (P : PlaceChoices) {u v : ℝ} {q : ℕ}
include P in
theorem switch (hu : 0 ≤ u) (hv : u ≤ v) (hq : q ∈ moduli u) (a : ℕ) :
    |price (grid (stride u) a) u v - price (clock q) u v| ≤ allowance := by
  refine le_trans ?_ (limit hu)
  apply GreenWordBridge.switch_price P _ _ _ hu hv
  intro k _
  refine ⟨?_,in_word hq k⟩
  have ha := grid_age a k (positive u)
  have hc : grid (stride u) a k ≤ k := Nat.sub_le _ _
  exact mem_Icc.mpr ⟨by omega,by omega⟩

theorem individual (hu : 0 ≤ u) (hv : u ≤ v) (hq : q ∈ moduli u) :
    wrong u v (sample P (clock q)) ≤ allowance ∧
    |area P u v - price (clock q) u v| ≤ allowance ∧
    0 ≤ fit u v - R u v (sample P (clock q)) ∧
    fit u v - R u v (sample P (clock q)) ≤ 4 * allowance := by
  obtain ⟨hl,hr⟩ := mem_Ioc.mp hq
  have hf := limit hu
  obtain ⟨hw,hp,hn,he⟩ := GreenWordBridge.joint P (clock q) (clock_le q) (2*stride u)
    hu hv (fun k _ => (age ((positive u).trans hl) k).trans hr)
  exact ⟨hw.trans hf,hp.trans hf,hn,he.trans (mul_le_mul_of_nonneg_left hf (by norm_num))⟩

theorem switch_response (hu : 0 ≤ u) (hv : u ≤ v) (hq : q ∈ moduli u) (a : ℕ) :
    |R u v (sample P (grid (stride u) a)) - R u v (sample P (clock q))| ≤ 4 * allowance := by
  obtain ⟨hn,he⟩ := (individual P hu hv hq).2.2
  have h := GreenWordBridge.joint P (grid (stride u) a) (fun _ => Nat.sub_le _ _)
    (2*stride u) hu hv (fun k _ => by have := grid_age a k (positive u); omega)
  obtain ⟨hn',he'⟩ := h.2.2
  exact abs_le.mpr ⟨by linarith only [hn,he',limit hu],by linarith only [he,hn']⟩

#print axioms count
#print axioms clock_le
#print axioms age
#print axioms one
#print axioms sampled_times
#print axioms limit
#print axioms in_word
#print axioms switch
#print axioms individual
#print axioms switch_response
end GreenInsideOut
