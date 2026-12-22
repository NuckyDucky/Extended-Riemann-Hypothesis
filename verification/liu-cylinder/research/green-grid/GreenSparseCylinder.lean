import GreenCarryCriterion
import GreenSampleClock
import GreenSampleDrift
import PrimeHornMarkerQuadrature

/-! Sparse observations of the discriminant-23 dyadic prime wave.
All input prime weights are retained. The sampling rule is chosen before
the current cell is read. There is no zero estimate among the hypotheses. -/
noncomputable section
namespace GreenSparseCylinder
open Finset PrimeHorn PrimeHorn.AllRanks FieldTarget GreenWaveCell GreenPrimeTest
open GreenPreviousSigns GreenRankCarry GreenWindowTensor GreenReverseBudget
open GreenSampleDrift (sample)
variable (P : PlaceChoices)

def bill (g : ℕ → ℕ) (u v : ℝ) :=
  GreenJoin.cost (s u v) (fun k => h u v k * Y (g k))

def budget (C u v : ℝ) := C * 32 * (Real.exp (-u/4) - Real.exp (-v/4))

theorem compare (g : ℕ → ℕ) {u v : ℝ} (hu : 0 ≤ u) (hv : u ≤ v) :
    |area P u v - bill g u v| ≤ ∑ k ∈ s u v, h u v k * |X k - Y (g k)| := by
  rw [area_eq_full_window P hu hv, area_eq_cost hu hv, bill,
    GreenJoin.cost_eq_join, GreenJoin.cost_eq_join]
  apply joinCost_abs_sub_le_of_block_errors (s u v)
    (fun k => h u v k * X k) (fun k => h u v k * Y (g k))
  intro k _
  rw [← mul_sub, abs_mul, abs_of_nonneg (h_nonneg u v k)]

/-- All three conclusions use the same readings and the same clipped weights. -/
theorem joint (g : ℕ → ℕ) (hg : ∀ k, g k ≤ k) {u v C : ℝ}
    (hu : 0 ≤ u) (hv : u ≤ v) (hc : ∀ k ∈ s u v, ((k+1-g k : ℕ):ℝ) ≤ C) :
    wrong u v (sample P g) ≤ budget C u v ∧
    |area P u v - bill g u v| ≤ budget C u v ∧
    0 ≤ fit u v - R u v (sample P g) ∧
    fit u v - R u v (sample P g) ≤ 4 * budget C u v := by
  have hf := GreenSampleDrift.full P g hg hu hv hc
  exact ⟨hf,(compare P g hu hv).trans (GreenSampleDrift.l1 P g hg hu hv hc),
    sub_nonneg.mpr ((le_abs_self _).trans (GreenSignEnvelope.envelope _ _ _)),
    (le_abs_self _).trans ((GreenSignEnvelope.error_bound _ _ _).trans
      (mul_le_mul_of_nonneg_left hf (by norm_num)))⟩

theorem additive {f g : ℝ → ℝ → ℝ} {C : ℝ}
    (h : ∀ {u v : ℝ}, 0 ≤ u → u ≤ v → f u v ≤ g u v + C) (hs : small g) : small f := by
  intro κ hk hk'
  have hp : 0 < κ/2 := by linarith
  obtain ⟨δ,hd,H⟩ := hs (κ/2) hp (by linarith)
  refine ⟨δ,hd,fun t => ?_⟩
  obtain ⟨u,hu,hr⟩ := H (max t (max 0 (max C 2 / (κ/2))))
  obtain ⟨ht,hb⟩ := max_le_iff.mp hu
  obtain ⟨h₀,h₁⟩ := max_le_iff.mp hb
  have hv : u ≤ (1+δ)*u := by linarith [mul_nonneg hd.le h₀]
  have hm := (div_le_iff₀ hp).mp h₁
  have he : max C 2 ≤ Real.exp (κ/2*u) := by
    linarith only [hm,Real.add_one_le_exp (κ/2*u)]
  obtain ⟨hc,h₂⟩ := max_le_iff.mp he
  refine ⟨u,ht,(h h₀ hv).trans ?_⟩
  rw [show κ*u = κ/2*u + κ/2*u by ring, Real.exp_add]
  linarith only [hr,hc,mul_le_mul_of_nonneg_right h₂ (Real.exp_pos (κ/2*u)).le]

theorem bounded {u v C L : ℝ} (hC : 0 ≤ C) (hc : C ≤ L * Real.exp (u/4)) :
    budget C u v ≤ L*32 := by
  unfold budget
  calc
    _ ≤ C * 32 * Real.exp (-u/4) := mul_le_mul_of_nonneg_left
      (sub_le_self _ (Real.exp_pos _).le) (by positivity)
    _ ≤ L * Real.exp (u/4) * 32 * Real.exp (-u/4) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hc (by norm_num)) (Real.exp_pos _).le
    _ = L*32 := by
      rw [mul_right_comm (L * _), mul_assoc L, ← Real.exp_add, show u/4 + -u/4 = 0 by ring,
        Real.exp_zero, mul_one]

/-- Even the sampling interval may grow with the left endpoint. -/
theorem cofinal (g : ℝ → ℕ → ℕ) (hg : ∀ u k, g u k ≤ k) {L : ℝ} (hL : 0 ≤ L)
    (hc : ∀ u : ℝ, 0 ≤ u → ∀ k, ((k+1-g u k : ℕ):ℝ) ≤ L * Real.exp (u/4)) :
    (CofinalGreenRankArea P ↔ small (fun u v => bill (g u) u v)) ∧
    (CofinalGreenRankArea P ↔ small (fun u v => R u v (sample P (g u)))) := by
  have aux {u v : ℝ} (hu : 0 ≤ u) (hv : u ≤ v) :
      wrong u v (sample P (g u)) ≤ L*32 ∧ |area P u v - bill (g u) u v| ≤ L*32 := by
    have H := joint P (g u) (hg u) hu hv (fun k _ => hc u hu k)
    have E := bounded (v := v) (mul_nonneg hL (Real.exp_pos (u/4)).le) le_rfl
    exact ⟨H.1.trans E, H.2.1.trans E⟩
  refine ⟨?_,GreenCarryCriterion.criterion P (fun u _ => sample P (g u))
    (C := L*32) (fun hu hv => (aux hu hv).1)⟩
  constructor
  · apply additive (g := area P) (C := L*32)
    intro u v hu hv
    linarith only [(abs_le.mp (aux hu hv).2).1]
  · apply additive (f := area P) (C := L*32)
    intro u v hu hv
    linarith only [(abs_le.mp (aux hu hv).2).2]

/-- A single residue class, with the initial zero used before the first observation. -/
def grid (Q a k : ℕ) := k - (k+a)%Q

theorem grid_is_sampled (Q a k : ℕ) : grid Q a k = 0 ∨ (grid Q a k + a)%Q = 0 := by
  by_cases h : k ≤ (k+a)%Q
  · exact Or.inl (Nat.sub_eq_zero_of_le h)
  right
  have h' := Nat.mod_add_div (k+a) Q
  have he : grid Q a k + a = Q * ((k+a)/Q) := by unfold grid; omega
  rw [he, Nat.mul_mod_right]

theorem grid_age {Q : ℕ} (a k : ℕ) (hq : 0 < Q) : k+1-grid Q a k ≤ Q := by
  have ht := Nat.mod_lt (k+a) hq
  unfold grid
  omega

theorem one_class {Q : ℕ} (a : ℕ) (hq : 0 < Q) :
    (CofinalGreenRankArea P ↔ small (bill (grid Q a))) ∧
    (CofinalGreenRankArea P ↔ small (fun u v => R u v (sample P (grid Q a)))) := by
  apply cofinal P (fun _ => grid Q a) (fun _ _ => Nat.sub_le _ _)
    (L := Q) (Nat.cast_nonneg _)
  intro u hu k
  exact (Nat.cast_le.mpr (grid_age a k hq)).trans
    (le_mul_of_one_le_right (Nat.cast_nonneg _) (Real.one_le_exp (by linarith)))

theorem with_greens (Q a : ℝ → ℕ) (hq : ∀ u, 0 < Q u) {L : ℝ} (hL : 0 ≤ L)
    (hc : ∀ u : ℝ, 0 ≤ u → (Q u : ℝ) ≤ L * Real.exp (u/4)) :
    (CofinalGreenRankArea P ↔ small (fun u v =>
      bill (GreenSampleClock.clock P (Q u) (a u)) u v)) ∧
    (CofinalGreenRankArea P ↔ small (fun u v =>
      R u v (GreenSampleClock.sampled P (Q u) (a u)))) := by
  apply cofinal P (fun u => GreenSampleClock.clock P (Q u) (a u))
    (fun u => GreenSampleClock.clock_le _ _ _) hL
  intro u hu k
  exact (Nat.cast_le.mpr (GreenSampleClock.age P _ _ (hq u) k)).trans (hc u hu)


/-- Two clocks can differ only by the larger individual error budget.
The comparison keeps the signed response, including all cancellations. -/
theorem offset_stability (g d : ℕ → ℕ) (hg : ∀ k, g k ≤ k) (hd : ∀ k, d k ≤ k)
    {u v C : ℝ} (hu : 0 ≤ u) (hv : u ≤ v)
    (hc : ∀ k ∈ s u v, ((k+1-g k : ℕ):ℝ) ≤ C)
    (hc' : ∀ k ∈ s u v, ((k+1-d k : ℕ):ℝ) ≤ C) :
    |R u v (sample P g) - R u v (sample P d)| ≤ 4 * budget C u v := by
  obtain ⟨hm,hM⟩ := (joint P g hg hu hv hc).2.2
  obtain ⟨hn,hN⟩ := (joint P d hd hu hv hc').2.2
  exact abs_le.mpr ⟨by linarith only [hM,hn], by linarith only [hN,hm]⟩

def stride (u : ℝ) := max 1 ⌊Real.exp (u/4)⌋₊

theorem stride_le {u : ℝ} (hu : 0 ≤ u) : (stride u : ℝ) ≤ Real.exp (u/4) := by
  unfold stride
  rw [Nat.cast_max, Nat.cast_one]
  exact max_le (Real.one_le_exp (by linarith)) (Nat.floor_le (Real.exp_pos _).le)

theorem growing (a : ℝ → ℕ) :
    (CofinalGreenRankArea P ↔ small (fun u v => bill (grid (stride u) (a u)) u v)) ∧
    (CofinalGreenRankArea P ↔ small (fun u v => R u v (sample P (grid (stride u) (a u))))) := by
  apply cofinal P (fun u => grid (stride u) (a u)) (fun _ _ => Nat.sub_le _ _)
    (L := 1) (by norm_num)
  intro u hu k
  have hp : 0 < stride u := lt_of_lt_of_le (by decide : 0 < (1:ℕ)) (le_max_left _ _)
  rw [one_mul]
  exact (Nat.cast_le.mpr (grid_age (a u) k hp)).trans (stride_le hu)

#print axioms offset_stability
#print axioms stride_le
#print axioms growing
#print axioms compare
#print axioms joint
#print axioms additive
#print axioms bounded
#print axioms cofinal
#print axioms grid_is_sampled
#print axioms grid_age
#print axioms one_class
#print axioms with_greens
end GreenSparseCylinder
