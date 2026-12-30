import RayWide
import OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Round.Mesh
import OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Round.Choice
import OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Round.Sampling

/-! ## A closed fundamental band from one lift per mesh cell -/
noncomputable section
namespace OrbArithmetic.Sharp
open Filter Real Finset MeasureTheory
open OAI.NumberTheory.ExtendedRiemannHypothesis Primes Primes.Round
open scoped Classical Topology
set_option maxHeartbeats 900000
set_option maxRecDepth 6000
set_option linter.concreteInstances false

variable {h : ℝ} {N : ℕ} (g : Mesh h N)

lemma cell_lt (i : Fin N) (k : ℤ) : g.left i k < g.right i k := by
  have := g.period_pos
  have := g.size_pos
  exact sub_pos.mp (lt_of_lt_of_le (by positivity) (g.length i k).1)

lemma half_cover (v : ℝ) : ∃ i k, g.left i k ≤ v ∧ v < g.right i k := by
  obtain ⟨i,k,hl,hr⟩ := g.cover v
  rcases hr.lt_or_eq with l|e
  · exact ⟨i,k,hl,l⟩
  obtain ⟨j,l,_,he⟩ := g.right_eq_left i k
  rw [e,he]
  exact ⟨j,l,le_rfl,cell_lt g j l⟩

def cell (a : Fin N → ℤ) (i : Fin N) : ℝ × ℝ :=
  (exp (g.left i (a i)), exp (g.right i (a i)))

lemma cell_inj (a : Fin N → ℤ) : Function.Injective (cell g a) := by
  intro i j h
  have ll : g.left i (a i) = g.left j (a j) := exp_injective (congrArg Prod.fst h)
  by_contra he
  rcases g.separated he (a i) (a j) with h|h
  · exact (cell_lt g i (a i)).not_ge (h.trans_eq ll.symm)
  · exact (cell_lt g j (a j)).not_ge (h.trans_eq ll)

def liftBand (a : Fin N → ℤ) : Band where
  intervals := univ.image (cell g a)
  pos := by
    intro p hp
    obtain ⟨i,_,rfl⟩ := mem_image.mp hp
    exact exp_pos _
  lt := by
    intro p hp
    obtain ⟨i,_,rfl⟩ := mem_image.mp hp
    exact exp_lt_exp.mpr (cell_lt g i (a i))
  separated := by
    intro p hp q hq ne
    obtain ⟨i,_,rfl⟩ := mem_image.mp hp
    obtain ⟨j,_,rfl⟩ := mem_image.mp hq
    have ij : i ≠ j := fun e => ne (congrArg _ e)
    exact (g.separated ij (a i) (a j)).imp exp_le_exp.mpr exp_le_exp.mpr

lemma lift_count (a : Fin N → ℤ) : (liftBand g a).card = N := by
  change (univ.image (cell g a)).card = _
  rw [card_image_of_injective _ (cell_inj g a),card_univ,Fintype.card_fin]

lemma lift_mem (a : Fin N → ℤ) (v : ℝ) :
    exp v ∈ (liftBand g a).carrier ↔ ∃ i, g.left i (a i) ≤ v ∧ v ≤ g.right i (a i) := by
  rw [Band.mem_carrier]
  simp only [liftBand,mem_image,mem_univ,true_and,exists_exists_eq_and,cell,
    Set.mem_Icc,exp_le_exp]

lemma lift_length (a : Fin N → ℤ) : (liftBand g a).logLength = h := by
  unfold Band.logLength
  rw [show (liftBand g a).intervals = univ.image (cell g a) from rfl,sum_image (cell_inj g a).injOn]
  simp only [cell,log_exp,Mesh.left,Mesh.right,add_sub_add_right_eq_sub]
  rw [Fin.sum_univ_eq_sum_range (fun i => g.cut (i+1)-g.cut i),sum_range_sub,g.last,g.zero,sub_zero]

theorem lift_fundamental (a : Fin N → ℤ) {q : ℝ} (hq : 0 < q) (hlog : log q = h) :
    (liftBand g a).Fundamental q := by
  refine ⟨?_,(lift_length g a).trans hlog.symm⟩
  intro x hx
  obtain ⟨i,k,hl,hr⟩ := g.cover (log x)
  refine ⟨a i-k,?_⟩
  rw [← exp_log (mul_pos hx (zpow_pos hq (a i-k))),lift_mem,log_mul hx.ne'
    (zpow_pos hq _).ne',log_zpow,hlog,Int.cast_sub]
  refine ⟨i,?_⟩
  simp only [Mesh.left,Mesh.right] at hl hr ⊢
  constructor <;> linarith

#print axioms half_cover
#print axioms lift_mem
#print axioms lift_count
#print axioms lift_fundamental
end OrbArithmetic.Sharp
