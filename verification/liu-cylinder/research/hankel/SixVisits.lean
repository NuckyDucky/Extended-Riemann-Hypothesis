import FiveVisits
import CylinderPairTurn
import PaintBlockFit

/-!
Add a sixth choice to FiveVisits and identify its exact logical strength.
An equivalence between the painted estimate and a field assertion is
separate. No equidistribution or zero-location assumption is hidden in
the six-way disjunction.
-/
noncomputable section
namespace FieldTarget.CylinderThesis
open Filter ArtinPrimitiveRootsConjecture Finset DyadicPrimeWindow
open FieldTarget.Spire.Block
open TurnPulse TurnPulse.Pair

/-- A fixed schedule of samples. The set can include a progression filter. -/
structure PaintSchedule where
  cutoff : ℕ
  width : ℝ
  X : ℕ → ℝ
  row : ℕ → Finset ℕ

namespace PaintSchedule

def weight (m : ℕ) : ℝ := (m:ℝ)⁻¹
def abscissa (p : PaintSchedule) (m : ℕ) := Real.sqrt (p.X m)
def price (p : PaintSchedule) (m : ℕ) :=
  ordinate (fromPaint p.cutoff) p.width (p.X m) / p.abscissa m

def error (p : PaintSchedule) (j : ℕ) :=
  variance (p.row j) weight p.abscissa p.price

/-- The recorded second coefficient of the ordered, closed rectangles. -/
theorem read_error (p : PaintSchedule) (j : ℕ) :
    ∃ z : Spire.H,
      integrate (fun i => √(weight i) * p.abscissa i) (fun i => √(weight i) * p.price i)
          (p.row j).toList = Spire.Second.jet 1 0 z ∧
      z.re - xx (p.row j) weight p.abscissa - (z.imK/Triad.s)^2 /
        xx (p.row j) weight p.abscissa = p.error j := by
  exact raw_projection _ _ _ _ (fun i _ => by unfold weight; positivity)

theorem either_sign (p : PaintSchedule) (j : ℕ)
    (hp : 0 < xx (p.row j) weight p.abscissa) (c : ℝ) :
    lesser (p.row j) weight (err p.abscissa p.price c) ^ 2 ≤
      (∑ m ∈ p.row j, weight m) * p.error j :=
  floor_variance _ _ _ _ (fun i _ => by unfold weight; positivity)
    (fun i _ => Real.sqrt_nonneg _) hp c

def rate (p : PaintSchedule) (j : ℕ) :=
  Real.log (1+p.error j) / Real.log (j+2 : ℝ)

def Small (p : PaintSchedule) : Prop :=
  ∀ R : ℕ, ∃ᶠ j : ℕ in atTop, p.rate j ≤ 1 / ((R:ℝ)+1)

theorem no_small (p : PaintSchedule) (h : ¬ p.Small) :
    ∃ R₀ : ℕ, ∀ R ≥ R₀, ∀ᶠ j : ℕ in atTop, ¬ p.rate j ≤ 1 / ((R:ℝ)+1) := by
  obtain ⟨r,hr⟩ := not_forall.mp h
  refine ⟨r,fun R hR => ?_⟩
  have he : ∀ᶠ j : ℕ in atTop, ¬ p.rate j ≤ 1 / ((r:ℝ)+1) := not_frequently.mp hr
  filter_upwards [he] with j hj
  exact fun h' => hj (h'.trans (one_div_le_one_div_of_le (by positivity)
    (add_le_add_left (Nat.cast_le.mpr hR) _)))

end PaintSchedule

variable (K : Type) [Field K] [NumberField K]
def SixVisits (p : PaintSchedule) (score : ℕ → ℝ) (B : ℕ → ℕ)
    (pick : ∀ n, Row n → ℕ → Bool) : Prop :=
  ∀ R : ℕ, ∃ (A : ℝ) (V : Finset ℝ), ∃ δ > 0, ∃ᶠ j : ℕ in atTop,
    (FlexibleAt K B pick R A V j ∨ CylinderAt score R δ j) ∨
      p.rate j ≤ 1 / ((R:ℝ)+1)

/-- Exact split. The new condition stays visible on the right. -/
theorem six_iff_or (p : PaintSchedule) {score : ℕ → ℝ}
    (hscore : CofinalPositiveCellArea score → DedekindZetaRH K)
    (B : ℕ → ℕ) (pick : ∀ n, Row n → ℕ → Bool) :
    SixVisits K p score B pick ↔ DedekindZetaRH K ∨ p.Small := by
  constructor
  · intro h
    by_contra hn
    obtain ⟨hb,hs⟩ := not_or.mp hn
    obtain ⟨R₀,hR⟩ := flexible_failure K hb B pick
    obtain ⟨R₁,hS⟩ := p.no_small hs
    apply hb
    apply hscore
    intro κ hk _
    obtain ⟨r,hr⟩ := exists_nat_gt (1/κ)
    let R := max (max R₀ R₁) r
    have hr' : (r:ℝ) ≤ R := Nat.cast_le.mpr (le_max_right _ _)
    have hk' : 1 / ((R:ℝ)+1) ≤ κ := by
      rw [div_le_iff₀ (by positivity : (0:ℝ) < R+1), mul_comm, ← div_le_iff₀ hk]
      linarith only [hr,hr']
    obtain ⟨A,V,δ,hδ,hj⟩ := h R
    refine ⟨δ,hδ,?_⟩
    intro t
    obtain ⟨m,hm⟩ := exists_nat_gt t
    obtain ⟨j,hv,hp,hf,hjm⟩ := (hj.and_eventually
      ((hS R (by unfold R; omega)).and
        ((hR R (by unfold R; omega) A V).and (eventually_ge_atTop m)))).exists
    obtain ⟨u,hju,hw⟩ := (hv.resolve_right hp).resolve_left hf
    have hu : 0 ≤ u := (Nat.cast_nonneg j).trans hju
    exact ⟨u,hm.le.trans ((Nat.cast_le.mpr hjm).trans hju),hu,
      hw.trans (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hk' hu))⟩
  · rintro (hb|hs) R
    · obtain ⟨A,V,δ,hδ,hj⟩ := (five_visits_iff K hscore B pick).mp hb R
      exact ⟨A,V,δ,hδ,hj.mono fun _ h => Or.inl h⟩
    · exact ⟨0,∅,1,by norm_num,(hs R).mono fun _ h => Or.inr h⟩

theorem six_split [IsGalois ℚ K] (p : PaintSchedule)
    (B : ℕ → ℕ) (pick : ∀ n, Row n → ℕ → Bool) :
    SixVisits K p (centeredSplitPrimeCellScore K) B pick ↔ DedekindZetaRH K ∨ p.Small :=
  six_iff_or K p (split_area_field K) B pick

theorem six_split_of_transfer [IsGalois ℚ K] (p : PaintSchedule)
    (transfer : p.Small → DedekindZetaRH K)
    (B : ℕ → ℕ) (pick : ∀ n, Row n → ℕ → Bool) :
    SixVisits K p (centeredSplitPrimeCellScore K) B pick ↔ DedekindZetaRH K :=
  (six_split K p B pick).trans ⟨fun h => h.elim id transfer, Or.inl⟩

#print axioms PaintSchedule.read_error
#print axioms PaintSchedule.either_sign
#print axioms six_split
#print axioms six_split_of_transfer
end FieldTarget.CylinderThesis
