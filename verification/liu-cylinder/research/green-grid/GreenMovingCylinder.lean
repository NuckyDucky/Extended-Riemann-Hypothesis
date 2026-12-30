import GreenStationary
import GreenErrorWindow
import GreenSignedError

/-! The entire cylinder has the window's own log coordinates. A change of
frame preserves every signed mass, including the two clipped end cells. -/
noncomputable section
namespace GreenMovingCylinder
open Finset Filter Topology PrimeHorn PrimeHorn.AllRanks FieldTarget GreenWaveCell
open GreenErrorWindow
open private clippedLogEndpoint from DyadicCellArea

def edge (U V : ℝ) := clippedLogEndpoint U V
def width (U V : ℝ) (i : ℕ) := edge U V (i+1) - edge U V i
def density (U V : ℝ) (i : ℕ) := h U V i / width U V i

theorem endpoints {U V : ℝ} (hu : 0 ≤ U) (hv : U ≤ V) :
    edge U V ⌊Real.exp U⌋₊ = U ∧ edge U V ⌈Real.exp V⌉₊ = V := by
  have hl : 1 ≤ ⌊Real.exp U⌋₊ := Nat.le_floor (by simpa using Real.one_le_exp hu)
  have hp : 0 < (⌊Real.exp U⌋₊ : ℝ) := by exact_mod_cast hl
  have hq := (Real.exp_pos V).trans_le (Nat.le_ceil (Real.exp V))
  unfold edge clippedLogEndpoint
  exact ⟨max_eq_left ((min_le_right V _).trans
    ((Real.log_le_iff_le_exp hp).mpr (Nat.floor_le (Real.exp_nonneg U)))),
    by rw [min_eq_left ((Real.le_log_iff_exp_le hq).mpr (Nat.le_ceil _)), max_eq_right hv]⟩

theorem span {U V : ℝ} (hu : 0 ≤ U) (hv : U ≤ V) :
    ∑ i ∈ s U V, width U V i = V-U := by
  have hle : ⌊Real.exp U⌋₊ ≤ ⌈Real.exp V⌉₊ := by
    exact_mod_cast (Nat.floor_le (Real.exp_nonneg U)).trans
      ((Real.exp_le_exp.mpr hv).trans (Nat.le_ceil (Real.exp V)))
  unfold s width
  rw [sum_Ico_eq_sub _ hle, sum_range_sub, sum_range_sub,
    (endpoints hu hv).1, (endpoints hu hv).2]
  ring

theorem weight (U V : ℝ) (i : ℕ) : width U V i * density U V i = h U V i := by
  by_cases he : width U V i = 0
  · have ht := sub_eq_zero.mp he
    unfold edge at ht
    rw [he,zero_mul,h,ht,sub_self,mul_zero]
  exact mul_div_cancel₀ _ he

theorem both_frames {U V : ℝ} (hv : U < V) (i : ℕ) :
    width U V i * density U V i = GreenStationary.T U V * GreenStationary.width U V i := by
  rw [weight, GreenStationary.step, mul_div_cancel₀ _ (GreenStationary.pos hv).ne']

/-- W carries the raw signed prediction on each cell. -/
def mass (U V : ℝ) (W : ℕ → ℝ) (i : ℕ) := width U V i * density U V i * W i
def err (U V : ℝ) (W : ℕ → ℝ) (i : ℕ) := mass U V X i - mass U V W i

theorem read_error (U V : ℝ) (W : ℕ → ℝ) (m n : ℕ → ℕ) (i : ℕ) :
    GreenSignedError.delta (GreenSignedError.layer (mass U V X i) (m i))
      (GreenSignedError.layer (mass U V W i) (n i)) = err U V W i :=
  GreenSignedError.exact_delta _ _ _ _

def J (U V : ℝ) (W : ℕ → ℝ) (t : ℝ) :=
  GreenJoin.cost (s U V) (fun i => path (mass U V W) (err U V W) t i)

def adjusted (U V : ℝ) (W : ℕ → ℝ) :=
  tangent (s U V) (mass U V W) (err U V W)
def upper (U V : ℝ) (W : ℕ → ℝ) :=
  adjusted U V W + envelope (s U V) (mass U V W) (err U V W)

variable (P : PlaceChoices) {U V : ℝ} (hu : 0 ≤ U) (hv : U ≤ V) (W : ℕ → ℝ)

theorem predicted (U V : ℝ) (W : ℕ → ℝ) :
    J U V W 0 = GreenJoin.cost (s U V) (mass U V W) := by
  simp only [J,path,zero_mul,add_zero]

theorem derivative (U V : ℝ) (W : ℕ → ℝ) :
    Tendsto (fun t => (J U V W t - J U V W 0)/t) (𝓝[>] (0:ℝ))
      (𝓝 (slope (s U V) (mass U V W) (err U V W))) := by
  rw [predicted]
  exact GreenErrorWindow.limit _ _ _

include hu hv in
theorem whole : J U V W 1 = area P U V := by
  rw [area_eq_full_window P hu hv, area_eq_cost hu hv]
  simp only [J,path,err,one_mul,mass,weight, show ∀ a b : ℝ, a + (b-a) = b by intros; ring]

include hu hv in
theorem closed :
    area P U V = adjusted U V W + turns (s U V) (mass U V W) (err U V W) := by
  rw [← whole P hu hv W]
  simpa only [J,path,one_mul,adjusted] using exact_price (s U V) (mass U V W) (err U V W)

include hu hv in
theorem bounds :
    adjusted U V W ≤ area P U V ∧ area P U V ≤ upper U V W ∧
    upper U V W ≤ adjusted U V W + energy (s U V) (mass U V W) (err U V W) := by
  rw [← whole P hu hv W]
  simpa only [J,path,one_mul,upper,adjusted] using estimates (s U V) (mass U V W) (err U V W)

include hu hv in
theorem select {ι : Type*} (menu : Finset ι) (hm : menu.Nonempty) (rules : ι → ℕ → ℝ) :
    ∃ j ∈ menu, area P U V ≤ upper U V (rules j) ∧
      ∀ i ∈ menu, upper U V (rules j) ≤ upper U V (rules i) := by
  obtain ⟨j,hj,h⟩ := menu.exists_min_image (fun i => upper U V (rules i)) hm
  exact ⟨j,hj,(bounds P hu hv (rules j)).2.1,h⟩

theorem cofinal (H : ∀ κ : ℝ, 0 < κ → κ < 1/2 → ∃ δ > 0, ∀ t : ℝ, ∃ U ≥ t,
    ∃ W : ℕ → ℝ, upper U ((1+δ)*U) W ≤ Real.exp (κ*U)) : CofinalGreenRankArea P := by
  intro κ hk hh
  obtain ⟨δ,hd,h⟩ := H κ hk hh
  refine ⟨δ,hd,fun t => ?_⟩
  obtain ⟨u,hu,w,hb⟩ := h (max t 0)
  obtain ⟨ht,hp⟩ := max_le_iff.mp hu
  exact ⟨u,ht,((bounds P hp (by nlinarith [mul_nonneg hd.le hp] : u ≤ (1+δ)*u) w).2.1).trans hb⟩

#print axioms endpoints
#print axioms span
#print axioms weight
#print axioms both_frames
#print axioms read_error
#print axioms predicted
#print axioms derivative
#print axioms whole
#print axioms closed
#print axioms bounds
#print axioms select
#print axioms cofinal
end GreenMovingCylinder
