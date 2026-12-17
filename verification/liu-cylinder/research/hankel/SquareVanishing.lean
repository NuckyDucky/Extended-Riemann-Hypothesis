import SquareLocalMargin

/-! An error that vanishes after taking the high-degree limit is enough.
The order of the limits matters. No uniform rate across polynomials is assumed. -/
noncomputable section
namespace FieldTarget.NewtonReview.SquareTest.PoleShift
open Filter Topology ArtinPrimitiveRootsConjecture
open EndpointReview SpectralReview

variable (K : Type) [Field K] [NumberField K]

def fresh (N : ℕ) (p : ℕ → ℝ) :=
  Q (9/4) (arithmetic K) N p 0 - 4*Q (9/4) (arithmetic K) N p 1 +
    4*Q (9/4) (arithmetic K) N p 2

theorem coordinates (a b c : ℝ) :
    let u := a - 2*b
    let v := a - 4*c
    a - 4*b + 4*c = 2*u - v ∧ b^2 - a*c = (u^2 - a*(2*u-v))/4 := by
  dsimp only
  constructor <;> ring

theorem gap_iff (a b c M : ℝ) (ha : 0 < a) :
    b^2-a*c ≤ M*(a-2*b)^2 ↔
      -(4*M-1)*(a-2*b)^2/a ≤ a-4*b+4*c := by
  rw [div_le_iff₀ ha]
  constructor <;> intro h <;> linarith only [h]

theorem pole_removed (N : ℕ) (p : ℕ → ℝ) :
    let r := Q (9/4) (arithmetic K) N p
    let z := Q (9/4) (atTwo K) N p
    r 0-2*r 1 = z 0-2*z 1 ∧ r 0-4*r 2 = z 0-4*z 2 := by
  dsimp only
  simp only [adjustment]
  constructor <;> ring

theorem fresh_limit (N : ℕ) (p : ℕ → ℝ) (s : ℝ) :
    Tendsto (fun n : ℕ => fresh K (n+1) (bump N p s n)) atTop (𝓝 (fresh K N p)) := by
  have h := bump_limit K N p s
  have ht := ((h 0).sub ((h 1).const_mul 4)).add ((h 2).const_mul 4)
  unfold fresh
  convert ht using 2
  ring

def Vanishing : Prop :=
  ∀ (N : ℕ) (p : ℕ → ℝ), ∃ E : ℝ → ℝ, Tendsto E atTop (𝓝 0) ∧
    ∃ᶠ s : ℝ in atTop, ∃ᶠ n : ℕ in atTop, -E s ≤ fresh K (n+1) (bump N p s n)

theorem second_of_vanishing (h : Vanishing K) : Second K := by
  intro N p
  obtain ⟨E,hE,hs⟩ := h N p
  have hh : ∃ᶠ s : ℝ in atTop, -E s ≤ fresh K N p :=
    hs.mono fun s hn => ge_of_tendsto_of_frequently (fresh_limit K N p s) hn
  have he := le_of_tendsto_of_frequently hE.neg hh
  unfold fresh at he
  linarith only [he]

theorem field_iff_vanishing : DedekindZetaRH K ↔ Vanishing K := by
  refine ⟨?_,fun h => (field_iff_second K).mpr (second_of_vanishing K h)⟩
  intro h N p
  have hs := (field_iff_second K).mp h
  refine ⟨fun _ => 0,tendsto_const_nhds,Eventually.frequently (Eventually.of_forall fun s =>
    Eventually.frequently (Eventually.of_forall fun n => ?_))⟩
  unfold fresh
  linarith only [hs (n+1) (bump N p s n)]

theorem inverse_suffices
    (h : ∀ (N : ℕ) (p : ℕ → ℝ), ∃ᶠ s : ℝ in atTop, ∃ᶠ n : ℕ in atTop,
      -s⁻¹ ≤ fresh K (n+1) (bump N p s n)) : DedekindZetaRH K :=
  (field_iff_vanishing K).mpr fun N p => ⟨fun s => s⁻¹,tendsto_inv_atTop_zero,h N p⟩

theorem statement_iff_vanishing :
    ExtendedRiemannHypothesis.Statement ↔
      ∀ (L : Type) [Field L] [NumberField L], Vanishing L :=
  ⟨fun h L _ _ => (field_iff_vanishing L).mp ((PaintBlock.entire_iff_field L).mp (h L)),
   fun h L _ _ => (PaintBlock.entire_iff_field L).mpr ((field_iff_vanishing L).mpr (h L))⟩

#print axioms statement_iff_vanishing
#print axioms inverse_suffices
end FieldTarget.NewtonReview.SquareTest.PoleShift
end
