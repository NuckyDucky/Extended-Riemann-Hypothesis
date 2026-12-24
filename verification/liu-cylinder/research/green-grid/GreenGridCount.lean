import GreenGridRefine
import GreenGridPack

/-! Transfer a one-sided prime estimate on regular bands to a
survivor count for the actual recursive quaternion test. -/
noncomputable section
namespace GreenGrid.Direct
open Real Filter NumberField Finset FieldTarget FieldTarget.PrimePairs AxisSparse
open OAI.NumberTheory.ExtendedRiemannHypothesis.Primes
open scoped Classical
variable {K : Type} [Field K] [NumberField K] {q : ℕ} {P : ScaleParams}


def resize (P : ScaleParams) (z : ℝ) (hz : 0 < z) : ScaleParams :=
  ⟨P.J,P.J_large,z,hz⟩

def live (s : Scale q P) (g : Gal(K/ℚ)) (R : Choices) (a L : ℝ) (n : ℕ) :=
  hits s.b P.c (P.c/2) a (fun y => L ≤ sweep (response s g R) n y (y+P.c/2))

variable {s : Scale q P} {g : Gal(K/ℚ)} {a z T : ℝ}

/-- One valid interval per surviving start. Keep the original exponent,
base, core and field. Only the band of dilations and c change. -/
theorem rebuild (hz : 0 < z) (hz' : z ≤ P.c/4) (ha : 0 ≤ a) (ha' : a < P.c/2)
    {I : Finset ℕ} (hi : I ⊆ tiles s a) (hn : z * log s.m ≤ (I.card:ℝ))
    (high : ∀ j ∈ I, ∀ u ∈ Set.Icc (start s a j) (start s a j+P.c/2),
      base K q + T ≤ reading s g (exp u)) :
    ∃ s' : Scale q (resize P z hz), s'.b = s.b ∧ s'.m = s.m ∧
      ∀ t ∈ s'.H.carrier, base K q + T ≤ reading s' g t := by
  let s' : Scale q (resize P z hz) :=
    ⟨s.b,s.m,s.u,s.b_ge,s.m_eq,s.m_pow,s.L,s.core,bandOf s a I,
      s.regL,packed hz hz' ha ha' hi hn⟩
  refine ⟨s',rfl,rfl,?_⟩
  intro t ht
  obtain ⟨i,hi,ht'⟩ := (bandOf s a I).mem_carrier.mp ht
  obtain ⟨j,hj,rfl⟩ := mem_image.mp hi
  have ht0 := (bandOf s a I).pos_of_mem ht
  have h := high j hj (log t) ⟨(le_log_iff_exp_le ht0).mpr ht'.1,
    (log_le_iff_le_exp ht0).mpr ht'.2⟩
  rw [exp_log ht0] at h
  exact h

theorem count (hz : 0 < z) (hz' : z ≤ P.c/4) (ha : 0 ≤ a) (ha' : a < P.c/2)
    (hT : 0 < T)
    (stop : ∀ s' : Scale q (resize P z hz), s'.b = s.b → s'.m = s.m →
      ¬ ∀ t ∈ s'.H.carrier, base K q + T ≤ reading s' g t) :
    ∀ᶠ n : ℕ in atTop, ∀ R : Choices, (∀ u, sparse s (exp u) (R u)) →
      ∀ L : ℝ, T^2 ≤ L → ((live s g R a L n).card:ℝ) < z * log s.m := by
  have all := (eventually_all_finset (tiles s a)).mpr
    (fun j _ => certify s g hT (start s a j) (start s a j+P.c/2))
  filter_upwards [all] with n hn R hr L hL
  by_contra! h
  have sub : live s g R a L n ⊆ tiles s a := filter_subset _ _
  have high : ∀ j ∈ live s g R a L n, ∀ u ∈ Set.Icc (start s a j) (start s a j+P.c/2),
      base K q + T ≤ reading s g (exp u) :=
    fun j hj => hn j (sub hj) R hr (hL.trans (mem_filter.mp hj).2)
  obtain ⟨s',hb,hm,he⟩ := rebuild hz hz' ha ha' sub h high
  exact stop s' hb hm he

#print axioms rebuild
#print axioms count
end GreenGrid.Direct
