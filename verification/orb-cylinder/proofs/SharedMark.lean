import PrimeOrbQuaternionProduct29

/-! Reading the active part of a signed integer mark from cyclic cuts.
The row and target have different inversion hypotheses. -/
noncomputable section
namespace OrbWalk.Mark
open PrimeOrb.QuaternionScan
open FieldTarget.Spire FieldTarget.Spire.Block
open FieldTarget.CylinderThesis.Triad (s)
open Finset
set_option maxHeartbeats 850000

def score (L F g f : ℤ) := (L+1)*g*f - F*g*|f|

theorem join {p q : P} {a b l m h k : ℝ} (hp : Closed p a l h) (hq : Closed q b m k) :
    Closed (p*q) (a+b) (l+m) (h+k) := by
  have hp' : low p = Second.jet 1 0 (ink a l h) := Second.jet_inj.mpr hp
  have hq' : low q = Second.jet 1 0 (ink b m k) := Second.jet_inj.mpr hq
  apply Second.jet_inj.mp
  change low (p*q) = _
  rw [low_mul,hp',hq',merge]

/-- The two pieces of the remaining list surround the fixed original calibration.
M,N and G,H give the two pieces' undoubled mixed totals. -/
theorem turn_score {p q : P} {a b : ℝ} (M N G H g f : ℤ)
    (hp : Closed p a (2*(M : ℝ)) (2*(G : ℝ)))
    (hq : Closed q b (2*(N : ℝ)) (2*(H : ℝ))) :
    diff (square (2*g) f) (p*calibration*q) =
       base (8*s*(score (M+N+g*|f|) (G+H+g*f) g f : ℝ)) := by
  have h : Closed (square (2*g) f) ((2*(g : ℝ))^2+(f : ℝ)^2)
      (2*(g : ℝ)*|(f : ℝ)|) (2*(g : ℝ)*(f : ℝ)) :=
    Second.jet_inj.mp ((low_square _ _).trans (tile_eq _ _))
  rw [difference h (join (join hp closed_calibration) hq)]
  congr 1
  simp only [score,Int.cast_sub,Int.cast_mul,Int.cast_add,Int.cast_one,Int.cast_abs]
  ring

variable {I J : Type} [Fintype I]

def unsigned (f g : I → ℤ) := ∑ i, g i * |f i|

theorem parity (f g : I → ℤ) : (2:ℤ) ∣ unsigned f g - pairing f g := by
  unfold unsigned pairing
  rw [← sum_sub_distrib]
  apply Finset.dvd_sum
  intro i _
  rcases le_total 0 (f i) with h | h
  · rw [abs_of_nonneg h, mul_comm]
    simp
  · rw [abs_of_nonpos h]
    exact ⟨-(g i * f i),by ring⟩

theorem no_cancel (f g : I → ℤ) (h : pairing f g = 0) : unsigned f g + 1 ≠ 0 := by
  have e := parity f g
  omega

theorem row (f g : I → ℤ) (h : pairing f g = 0) (i : I) {z : ℤ} (hg : g i ≠ 0) :
    score (unsigned f g) (pairing f g) (g i) (f i) = (unsigned f g+1)*g i*z ↔ f i = z := by
  simp only [score,h,zero_mul,sub_zero]
  exact mul_right_inj' (mul_ne_zero (no_cancel f g h) hg)

theorem bound (f g : I → ℤ) (hg : ∀ i, 0 ≤ g i) :
    |pairing f g| ≤ unsigned f g := by
  unfold pairing unsigned
  apply le_trans (abs_sum_le_sum_abs _ _)
  apply Finset.sum_le_sum
  intro i _
  rw [abs_mul,abs_of_nonneg (hg i),mul_comm]

/-- Strict monotonicity on any positive target coordinate. -/
theorem target {L F g : ℤ} (h : |F| ≤ L) (hg : 0 < g) :
    StrictMono (score L F g) := by
  have hf := abs_le.mp h
  intro a b hab
  unfold score
  rcases le_total 0 a with ha | ha
  · rw [abs_of_nonneg ha, abs_of_nonneg (ha.trans hab.le)]
    nlinarith only [mul_pos (mul_pos (show 0 < L+1-F by omega) hg) (sub_pos.mpr hab)]
  · rcases le_total b 0 with hb | hb
    · rw [abs_of_nonpos ha, abs_of_nonpos hb]
      nlinarith only [mul_pos (mul_pos (show 0 < L+1+F by omega) hg) (sub_pos.mpr hab)]
    · rw [abs_of_nonpos ha, abs_of_nonneg hb]
      have e : 0 < g * (b-a) := mul_pos hg (sub_pos.mpr hab)
      nlinarith only [e, mul_nonneg (mul_nonneg (show 0 ≤ L-F by omega) hg.le) hb,
        mul_nonpos_of_nonneg_of_nonpos (mul_nonneg (show 0 ≤ L+F by omega) hg.le) ha]

/-- Agreement only on overlapping active support suffices, including a target row. -/
theorem glue (f g : J → I → ℤ) {B : ℤ} (hb : 0 ≤ B)
    (height : ∀ j i, g j i ≠ 0 → |f j i| ≤ B)
    (agree : ∀ j k i, g j i ≠ 0 → g k i ≠ 0 → f j i = f k i) :
    ∃ u : I → ℤ, (∀ i, |u i| ≤ B) ∧ (∀ j i, g j i ≠ 0 → u i = f j i) ∧
      ∀ j, pairing u (g j) = pairing (f j) (g j) := by
  classical
  have e : ∀ i, ∃ z : ℤ, |z| ≤ B ∧ ∀ j, g j i ≠ 0 → z = f j i := by
    intro i
    by_cases h : ∃ j, g j i ≠ 0
    · obtain ⟨j,hj⟩ := h
      exact ⟨_,height j i hj,fun k hk => agree j k i hj hk⟩
    · exact ⟨0,by simpa using hb,fun j hj => False.elim (h ⟨j,hj⟩)⟩
  choose u hu using e
  refine ⟨u,fun i => (hu i).1,fun j i => (hu i).2 j,fun j => ?_⟩
  unfold pairing
  apply Finset.sum_congr rfl
  intro i _
  by_cases h : g j i = 0
  · simp [h]
  · rw [(hu i).2 j h]

end OrbWalk.Mark
end
#print axioms OrbWalk.Mark.turn_score
#print axioms OrbWalk.Mark.row
#print axioms OrbWalk.Mark.bound
#print axioms OrbWalk.Mark.target
#print axioms OrbWalk.Mark.glue
