import OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Scale
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Trimming closed intervals while preserving interior junctions

Use the Band interface in OpenAI math (Primes/Band and Primes/Scale,
revision 0a7d702ba75db81ba09de7600adeefcd637588c1, Apache-2.0).
Keep exactly the endpoints whose closed δ-ball is already interior.
All other endpoints move inward by δ. The inner approximation has an
explicit length cost and contains every point of interior depth 2δ.
-/
namespace FieldTarget.AxisInterior
open Finset Real Set
open OAI.NumberTheory.ExtendedRiemannHypothesis.Primes
open scoped Classical

/-- A uniform upper bound for the logarithmic cost of one moving endpoint. -/
private theorem shift {b x y δ : ℝ} (hb : 0 < b) (hd : 0 ≤ δ)
    (hx : 1 / b ≤ x) (hxy : x ≤ y) (hy : y ≤ x + δ) :
    log y - log x ≤ b * δ := by
  have hx0 : 0 < x := (by positivity : 0 < 1/b).trans_le hx
  have hy0 := hx0.trans_le hxy
  rw [← log_div hy0.ne' hx0.ne']
  refine (log_le_sub_one_of_pos (div_pos hy0 hx0)).trans (sub_le_iff_le_add.mpr ?_)
  rw [div_le_iff₀ hx0]
  linarith only [hy,mul_le_mul_of_nonneg_right ((div_le_iff₀ hb).mp hx) hd]

/-- Closed depth in the interior of a band. -/
def Deep (L : Band) (δ x : ℝ) : Prop :=
  ∀ y : ℝ, |y - x| ≤ δ → y ∈ interior L.carrier

theorem trim (L : Band) {δ b : ℝ} (hd : 0 < δ) (hb : 0 < b)
    (hl : ∀ I ∈ L.intervals, 1/b ≤ I.1)
    (hw : ∀ I ∈ L.intervals, 2*δ < I.2-I.1) :
    ∃ C : Band, C.carrier ⊆ L.carrier ∧
      (∀ x ∈ C.carrier, Deep L (δ/2) x) ∧
      L.logLength - L.card * (2*b*δ) ≤ C.logLength ∧
      ∀ x, Deep L (2*δ) x → x ∈ C.carrier := by
  let f (I : ℝ × ℝ) := (if Deep L δ I.1 then I.1 else I.1+δ,
    if Deep L δ I.2 then I.2 else I.2-δ)
  have left (I : ℝ × ℝ) : I.1 ≤ (f I).1 ∧ (f I).1 ≤ I.1 + δ := by
    dsimp only [f]
    split <;> constructor <;> linarith only [hd]
  have right (I : ℝ × ℝ) : I.2-δ ≤ (f I).2 ∧ (f I).2 ≤ I.2 := by
    dsimp only [f]
    split <;> constructor <;> linarith only [hd]
  have width (I) (hi : I ∈ L.intervals) : (f I).1 < (f I).2 := by
    linarith only [(left I).2,(right I).1,hw I hi]
  have apart (I) (hi : I ∈ L.intervals) (J) (hj : J ∈ L.intervals) (hne : I ≠ J) :
      (f I).2 ≤ (f J).1 ∨ (f J).2 ≤ (f I).1 :=
    (L.separated _ hi _ hj hne).imp
      (fun h => (right I).2.trans (h.trans (left J).1))
      (fun h => (right J).2.trans (h.trans (left I).1))
  have inj : Set.InjOn f L.intervals := by
    intro I hi J hj eq
    by_contra h
    rcases apart I hi J hj h with h'|h'
    · rw [eq] at h'
      exact (width J hj).not_ge h'
    · rw [eq] at h'
      exact (width J hj).not_ge h'
  let C : Band := {
    intervals := L.intervals.image f
    pos := by
      intro a ha
      obtain ⟨I,hi,rfl⟩ := Finset.mem_image.mp ha
      exact (L.pos I hi).trans_le (left I).1
    lt := by
      intro a ha
      obtain ⟨I,hi,rfl⟩ := Finset.mem_image.mp ha
      exact width I hi
    separated := by
      intro a ha b hb' hne
      obtain ⟨I,hi,rfl⟩ := Finset.mem_image.mp ha
      obtain ⟨J,hj,rfl⟩ := Finset.mem_image.mp hb'
      exact apart I hi J hj (fun e => hne (congrArg f e)) }
  refine ⟨C,?_,?_,?_,?_⟩
  · intro x hx
    obtain ⟨a,ha,h⟩ := C.mem_carrier.mp hx
    obtain ⟨I,hi,rfl⟩ := Finset.mem_image.mp ha
    exact L.interval_subset hi ⟨(left I).1.trans h.1,h.2.trans (right I).2⟩
  · intro x hx y hy
    obtain ⟨a,ha,h⟩ := C.mem_carrier.mp hx
    obtain ⟨I,hi,rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨h1,h2⟩ := abs_le.mp hy
    rcases le_or_gt y I.1 with hyl|hyl
    · have hl' : Deep L δ I.1 := by
        by_contra hn
        have hle := h.1
        simp only [f,ite_eq_right hn] at hle
        linarith only [hle,h1,hyl,hd]
      exact hl' y (abs_le.mpr ⟨by linarith only [h1,hd,(left I).1,h.1],
        by linarith only [hyl,hd]⟩)
    rcases le_or_gt I.2 y with hyr|hyr
    · have hr' : Deep L δ I.2 := by
        by_contra hn
        have hle := h.2
        simp only [f,ite_eq_right hn] at hle
        linarith only [hle,h2,hyr,hd]
      exact hr' y (abs_le.mpr ⟨by linarith only [hyr,hd],
        by linarith only [h2,hd,(right I).2,h.2]⟩)
    exact interior_maximal (Ioo_subset_Icc_self.trans (L.interval_subset hi))
      isOpen_Ioo ⟨hyl,hyr⟩
  · have loss (I) (hi : I ∈ L.intervals) :
        log I.2 - log I.1 - 2*b*δ ≤ log (f I).2 - log (f I).1 := by
      have h₁ := shift hb hd.le (hl I hi) (left I).1 (left I).2
      have h₂ := shift hb hd.le (((hl I hi).trans (left I).1).trans (width I hi).le)
        (right I).2 (by linarith only [(right I).1])
      linarith only [h₁,h₂]
    have h := Finset.sum_le_sum loss
    rw [sum_sub_distrib,sum_const,nsmul_eq_mul] at h
    unfold Band.logLength
    dsimp only [C]
    rwa [sum_image inj]
  · intro x hd'
    have hx := interior_subset (hd' x (by rw [sub_self,abs_zero]; positivity))
    obtain ⟨I,hi,h⟩ := L.mem_carrier.mp hx
    have safe (z : ℝ) (hz : |z-x| ≤ δ) : Deep L δ z := by
      intro y hy
      apply hd'
      rw [show y-x = (y-z)+(z-x) by ring, two_mul]
      exact (abs_add_le _ _).trans (add_le_add hy hz)
    refine C.mem_carrier.mpr ⟨f I,Finset.mem_image_of_mem f hi,?_,?_⟩
    · dsimp only [f]
      split
      · exact h.1
      · rename_i hn
        by_contra! hlt
        exact hn (safe _ (abs_le.mpr ⟨by linarith only [hlt],by linarith only [h.1,hd]⟩))
    · dsimp only [f]
      split
      · exact h.2
      · rename_i hn
        by_contra! hlt
        exact hn (safe _ (abs_le.mpr ⟨by linarith only [h.2,hd],by linarith only [hlt]⟩))

end FieldTarget.AxisInterior

#print axioms FieldTarget.AxisInterior.trim
