import LayerMargin

/-! ## Bands kept inside each component -/
noncomputable section
namespace OrbArithmetic.Layers
open Filter Real NumberField FieldTarget
open OAI.NumberTheory.Transcendence.Tensor
open OAI.NumberTheory.ExtendedRiemannHypothesis
open Primes Activation Activation.High Activation.Extraction Activation.LowSensors
open OrbArithmetic.Windows
open scoped Topology Classical
set_option linter.concreteInstances false
set_option maxRecDepth 6000
set_option maxHeartbeats 950000
open MeasureTheory
open OrbArithmetic.Points

namespace Row
variable {c : ℝ} {N : ℕ} (R : Row c N)
variable {i j : Fin N} {I : Finset (Fin N)} {x : ℝ}

def lo (i : Fin N) := R.start i + inset c i
def hi (i : Fin N) := R.start i + R.width i - inset c i
def ends (i : Fin N) : ℝ × ℝ := (exp (R.lo i),exp (R.hi i))

lemma above (i : Fin N) : R.start i < R.lo i := lt_add_of_pos_right _ (inset_pos R.pos i)
lemma under (i : Fin N) : R.hi i < R.start i + R.width i := sub_lt_self _ (inset_pos R.pos i)
lemma room (i : Fin N) : R.lo i + c/2 ≤ R.hi i := by
  unfold lo hi
  linarith only [R.pos,R.low i,(inset_bounds R.pos i).2]
lemma wide (i : Fin N) : R.lo i < R.hi i :=
  (lt_add_of_pos_right _ (half_pos R.pos)).trans_le (R.room i)
lemma earlier (h : i < j) : R.hi j < R.lo i :=
  (R.under j).trans ((R.sep h).trans_lt (R.above i))
lemma strict : StrictAnti R.lo := fun _ j h => (R.wide j).trans (R.earlier h)
lemma ends_inj : Function.Injective R.ends := by
  intro i j h
  exact R.strict.injective (exp_injective (congrArg Prod.fst h))

def band (I : Finset (Fin N)) : Band where
  intervals := I.image R.ends
  pos := by
    intro p h
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp h
    exact exp_pos _
  lt := by
    intro p h
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp h
    exact exp_lt_exp.mpr (R.wide i)
  separated := by
    intro p h q k ne
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp h
    obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp k
    have hne : i ≠ j := fun e => ne (congrArg _ e)
    rcases lt_or_gt_of_ne hne with lt|lt
    · exact .inr (exp_le_exp.mpr (R.earlier lt).le)
    · exact .inl (exp_le_exp.mpr (R.earlier lt).le)

lemma loc (h : x ∈ (R.band I).carrier) :
    ∃ i ∈ I, log x ∈ Set.Icc (R.lo i) (R.hi i) := by
  have hx := (R.band I).pos_of_mem h
  obtain ⟨p,hp,hx'⟩ := (R.band I).mem_carrier.mp h
  obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hp
  exact ⟨i,hi,(le_log_iff_exp_le hx).mpr hx'.1,(log_le_iff_le_exp hx).mpr hx'.2⟩

lemma contains (h : i ∈ I) (hx : 0 < x) (u : log x ∈ Set.Icc (R.lo i) (R.hi i)) :
    x ∈ (R.band I).carrier :=
  (R.band I).interval_subset (Finset.mem_image_of_mem _ h)
    ⟨(le_log_iff_exp_le hx).mp u.1, (log_le_iff_le_exp hx).mp u.2⟩

lemma unique (h : x ∈ Set.Icc (R.lo i) (R.hi i))
    (h' : x ∈ Set.Icc (R.lo j) (R.hi j)) : i = j := by
  rcases lt_trichotomy i j with a|a|a
  · exact False.elim ((R.earlier a).not_ge (h.1.trans h'.2))
  · exact a
  · exact False.elim ((R.earlier a).not_ge (h'.1.trans h.2))

lemma length :
    (∑ i, R.width i) - 1 ≤ (R.band Finset.univ).logLength := by
  have eq : (R.band Finset.univ).logLength = ∑ i, (R.width i - 2*inset c i.val) := by
    rw [Band.logLength,band]
    simp only [Finset.sum_image R.ends_inj.injOn,ends,log_exp]
    apply Finset.sum_congr rfl
    intro i _
    unfold lo hi
    ring
  rw [eq,Finset.sum_sub_distrib]
  linarith only [total_loss R.pos N]
end Row

#print axioms Row.room
#print axioms Row.loc
#print axioms Row.contains
#print axioms Row.unique
#print axioms Row.length
end OrbArithmetic.Layers
