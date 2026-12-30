import WidthStretch
import Mathlib.Algebra.BigOperators.Intervals

/-! ## Independent lifts give a fundamental band of unchanged length -/
noncomputable section
namespace OrbArithmetic.Sampling
open Filter Real Finset
open OAI.NumberTheory.ExtendedRiemannHypothesis Primes
open FieldTarget.AxisInterior
open scoped Classical Topology
set_option maxHeartbeats 1000000
set_option maxRecDepth 6000
set_option linter.concreteInstances false

namespace Frame

variable (F : Frame)

variable (a : ℕ → ℕ)

lemma cell_lt (i c : ℕ) : (F.cell i c).1 < (F.cell i c).2 :=
  mul_lt_mul_of_pos_left (F.cut_mono (Nat.lt_succ_self _)) (F.sp c)

def band : Band where
  intervals := F.indices.image (fun i => F.cell i (a i))
  pos := by
    intro t ht
    obtain ⟨i,hi,rfl⟩ := mem_image.mp ht
    exact mul_pos (F.sp _) (F.dr.trans_le (F.cell_bounds hi).1)
  lt := by
    intro t ht
    obtain ⟨i,_,rfl⟩ := mem_image.mp ht
    exact F.cell_lt ..
  separated := by
    intro t ht u hu ne
    obtain ⟨i,hi,rfl⟩ := mem_image.mp ht
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hu
    exact F.separate hi hj (Or.inl (fun e => ne (by rw [e])))

lemma cell_inj : Set.InjOn (fun i => F.cell i (a i)) (F.indices : Set ℕ) := by
  intro i hi j hj eq
  change F.cell i (a i) = F.cell j (a j) at eq
  by_contra ne
  rcases F.separate (a := a i) (c := a j) hi hj (Or.inl ne) with u|v
  · rw [eq] at u
    exact (F.cell_lt _ _).not_ge u
  · rw [eq] at v
    exact (F.cell_lt _ _).not_ge v

lemma count : (F.band a).card = F.q*F.D - F.D := by
  change (F.indices.image _).card = _
  rw [card_image_of_injOn (F.cell_inj a),indices,Nat.card_Ico]

lemma region (ha : ∀ i, a i ≤ F.r) :
    (F.band a).carrier ⊆ Set.Icc (1/(F.b:ℝ)) (F.b:ℝ) := by
  intro x hx
  obtain ⟨t,ht,hl,hr⟩ := (F.band a).mem_carrier.mp hx
  obtain ⟨i,hi,rfl⟩ := mem_image.mp ht
  obtain ⟨l,r⟩ := F.limits hi (ha i)
  exact ⟨l.trans hl,hr.trans r⟩

lemma length : (F.band a).logLength = log F.q := by
  change ∑ t ∈ F.indices.image (fun i => F.cell i (a i)), (log t.2-log t.1) = _
  rw [sum_image (F.cell_inj a)]
  calc
    _ = ∑ i ∈ F.indices, (log (F.cut (i+1))-log (F.cut i)) := by
      refine sum_congr rfl fun i hi => ?_
      have l := F.dr.trans_le (F.cell_bounds hi).1
      have r := l.trans (F.cut_mono (Nat.lt_succ_self i))
      change log (F.stretch (a i)*F.cut (i+1))-log (F.stretch (a i)*F.cut i) = _
      rw [log_mul (F.sp _).ne' r.ne',log_mul (F.sp _).ne' l.ne']
      ring
    _ = _ := by
      rw [indices,Finset.sum_Ico_sub (fun i => log (F.cut i)) F.span.le,
        F.end_cut,F.start_cut,log_mul (zero_lt_one.trans F.qreal).ne' F.dr.ne']
      ring

theorem fundamental : (F.band a).Fundamental F.q := by
  refine ⟨?_,F.length a⟩
  intro x hx
  have b := F.br
  have d := F.dr
  have q := zero_lt_one.trans F.qreal
  obtain ⟨n,hn⟩ := (Band.fundamental_single zero_lt_one F.qreal F.qreal
    (by simp)).covers ((x*(F.b:ℝ))) (mul_pos hx b)
  rw [Band.carrier_single] at hn
  obtain ⟨i,hi,l,r⟩ := F.cover (t := (x*F.b*(F.q:ℝ)^n)*F.D)
    (by simpa using mul_le_mul_of_nonneg_right hn.1 d.le)
    (mul_le_mul_of_nonneg_right hn.2 d.le)
  refine ⟨n+(a i : ℤ),(F.band a).mem_carrier.mpr
    ⟨F.cell i (a i),mem_image_of_mem (fun t => F.cell t (a t)) hi,?_⟩⟩
  have eq : x*(F.q:ℝ)^(n+(a i : ℤ)) =
      F.stretch (a i) * (x*F.b*(F.q:ℝ)^n*F.D) := by
    rw [zpow_add₀ q.ne',zpow_natCast,stretch]
    field_simp
  rw [eq]
  exact ⟨mul_le_mul_of_nonneg_left l (F.sp _).le,mul_le_mul_of_nonneg_left r (F.sp _).le⟩

end Frame

#print axioms Frame.count
#print axioms Frame.region
#print axioms Frame.fundamental
end OrbArithmetic.Sampling
