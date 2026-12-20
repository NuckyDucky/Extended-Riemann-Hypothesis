import HelixAdaptive

/-! Exactly which schedules can recover all scalar traces? -/
noncomputable section
namespace FieldTarget.CylinderThesis.Ellipse.Corners.Census
open Finset ArithmeticFunction
variable {N d m t : ℕ}


variable {ps : List ℕ} {ι : Type*}

/-- A location detects the signed coefficient when none of the shifted factors
is a multiple of three. A list must detect every possible set of factors. -/
def covers (N : ℕ) (q : ι → Fin d → ℕ) : Prop :=
  ∀ x : Fin d → ℕ, weight x ∣ N → ∃ l, chi (weight (x+q l)) ≠ 0

def separates (ps : List ℕ) (N : ℕ) (q : ι → Fin ps.length → ℕ) : Prop :=
  Set.InjOn (fun f l => f (q l)) (allTraces ps N)

/-- If a whole schedule misses one pattern, both ellipses at the same
start agree on the schedule but disagree at a binary offset. -/
theorem hidden_labels (hi : independent ps) (hn : 0 < N)
    {x : Fin ps.length → ℕ} (hx : weight x ∣ N) :
    ∃ g ∈ grids ps N, ∀ j, (g j).1 = (g j).2 ↔ chi (weight (x+j)) = 0 := by
  obtain ⟨b,hb⟩ := hx
  have hb' : 0 < b := Nat.pos_of_mul_pos_left (hb ▸ hn : 0 < weight x*b)
  let r : Mark ps.length := (x,2*(b:ℤ))
  have hr : r ∈ marks ps.length N :=
    ⟨b,1,by simp [r,hb],by simp [r,show chi 1 = 1 by decide]⟩
  refine ⟨draw N r,?_,fun j => ?_⟩
  · rw [grids_image hi hn]
    exact ⟨r,hr,rfl⟩
  rw [← sub_eq_zero]
  change pairDiff (draw N r j) = 0 ↔ _
  rw [(read_shift hi hn hr j).2,mul_eq_zero,or_iff_left (show r.2 ≠ 0 by dsimp [r]; positivity)]

theorem must_cover (hi : independent ps) (hn : 0 < N)
    {q : ι → Fin ps.length → ℕ} (hs : separates ps N q) : covers N q := by
  intro x hx
  obtain ⟨g,hg,h⟩ := hidden_labels hi hn hx
  by_contra! hnz
  have he : (fun j => (g j).1) = (fun j => (g j).2) :=
    hs (Or.inl ⟨g,hg,rfl⟩) (Or.inr ⟨g,hg,rfl⟩)
      (funext fun i => (h _).mpr (hnz i))
  exact adjust_nonzero x ((h _).mp (congrFun he (adjust x)))

/-- A covering list of phases can be realized by actual locations.
There is only one position per phase, chosen independently of the input. -/
theorem realize_cover (hi : independent ps) (hn : 0 < N)
    {q : ι → Fin ps.length → ℕ} (hc : covers N q) :
    ∃ z : ι → Fin ps.length → ℕ, (∀ l i, z l i ≤ (phase (q l) '' allTraces ps N).ncard.choose 2) ∧
      separates ps N (fun l => q l + turns (z l)) := by
  choose z hz hs using fun l => select_phase hi hn (q l)
  refine ⟨z,hz,?_⟩
  intro f hf g hg he
  obtain ⟨x,a,u,h1⟩ := trace_model hi hn hf
  obtain ⟨y,b,v,h2⟩ := trace_model hi hn hg
  obtain ⟨l,hl⟩ := hc x h1.1
  exact phase_recovers hn h1 h2 (hs l f hf g hg (congrFun he l)) hl

theorem schedule_iff (hi : independent ps) (hn : 0 < N) :
    (∃ q : ι → Fin ps.length → ℕ, separates ps N q) ↔
      ∃ q : ι → Fin ps.length → ℕ, covers N q := by
  constructor
  · rintro ⟨q,h⟩
    exact ⟨q,must_cover hi hn h⟩
  · rintro ⟨q,h⟩
    obtain ⟨z,_,hz⟩ := realize_cover hi hn h
    exact ⟨_,hz⟩

#print axioms hidden_labels
#print axioms must_cover
#print axioms realize_cover
#print axioms schedule_iff
end FieldTarget.CylinderThesis.Ellipse.Corners.Census
