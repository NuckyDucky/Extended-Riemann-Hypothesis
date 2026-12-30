import RayCut
import OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.FrobRestrict

/-! ## Arithmetic Frobenius events for unions of conjugacy classes -/
noncomputable section
namespace OrbArithmetic.Sharp
open Filter Real Finset MeasureTheory
open OAI.NumberTheory.ExtendedRiemannHypothesis Primes
open scoped Classical Topology
set_option maxHeartbeats 900000
set_option maxRecDepth 6000
set_option linter.concreteInstances false

open NumberField OAI.NumberTheory.Transcendence.Arith
open scoped Pointwise

variable {K : Type} [Field K] [NumberField K]

def Stable (C : Finset (Gal(K/ℚ))) :=
  ∀ g ∈ C, ∀ u : Gal(K/ℚ), u*g*u⁻¹ ∈ C

def event (C : Finset (Gal(K/ℚ))) (p : Prime) :=
  ∃ v : FinPlace K, v.resPrime = p ∧ ∃ g ∈ C, IsFrob v g

variable [IsGalois ℚ K] {C : Finset (Gal(K/ℚ))} {p : Prime}

lemma transport {v w : FinPlace K} {g : Gal(K/ℚ)}
    (same : v.resPrime = w.resPrime) (hg : IsFrob v g) :
    ∃ u : Gal(K/ℚ), IsFrob w (u*g*u⁻¹) := by
  have under : v.asIdeal.under ℤ = w.asIdeal.under ℤ := by
    rw [v.under_int,w.under_int,same]
  obtain ⟨u,e⟩ := Algebra.IsInvariant.exists_smul_of_under_eq ℤ (𝓞 K) Gal(K/ℚ)
    v.asIdeal w.asIdeal under
  have f : IsArithFrobAt ℤ g v.asIdeal := fun x => by
    simpa only [FinPlace.resPrime, Ideal.absNorm_eq_natCard] using! hg.2 x
  have a : IsArithFrobAt ℤ (u*g*u⁻¹) w.asIdeal := e.symm ▸ (f.conj u)
  refine ⟨u,?_,fun x => ?_⟩
  · rw [FinPlace.e,e,Ideal.ramificationIdx_smul]
    exact hg.1
  · simpa only [FinPlace.resPrime, Ideal.absNorm_eq_natCard] using! a x

lemma event_all (hC : Stable C) (h : event C p) (w : FinPlace K) (hw : w.resPrime = p) :
    ∃ g ∈ C, IsFrob w g := by
  obtain ⟨v,hv,g,c,hg⟩ := h
  obtain ⟨u,hu⟩ := transport (hv.trans hw.symm) hg
  exact ⟨_,hC g c u,hu⟩

theorem indicator (hC : Stable C) (p : Prime) :
    ∑ g ∈ C, mass g p = if event C p then 1 else 0 := by
  rw [← sum_weight_pPlaces K p]
  simp only [OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.mass, frobPlaces,sum_filter]
  rw [sum_comm,ite_sum_zero]
  refine sum_congr rfl fun v hv => ?_
  have E := mem_pPlaces_iff.mp hv
  by_cases h : event C p
  · obtain ⟨g,c,hg⟩ := event_all hC h v E
    rw [ite_eq_left h,sum_eq_single_of_mem g c,ite_eq_left hg]
    exact fun j _ ne => ite_eq_right (fun he => ne (he.unique hg))
  · rw [ite_eq_right h]
    exact sum_eq_zero fun g c => ite_eq_right (fun z => h ⟨v,E,g,c,z⟩)

lemma full_event (K : Type) [Field K] [NumberField K] [IsGalois ℚ K] (p : Prime) :
    event (univ : Finset (Gal(K/ℚ))) p ↔ ∀ v : FinPlace K, v.resPrime = p → v.e = 1 := by
  constructor
  · intro h v hv
    obtain ⟨g,_,z⟩ := event_all (fun _ _ _ => mem_univ _) h v hv
    exact z.1
  · intro h
    have : Fact p.val.Prime := ⟨p.property⟩
    obtain ⟨v,hv⟩ := pPlaces_nonempty K p.val
    have e := mem_pPlaces_iff.mp hv
    obtain ⟨g,hg⟩ := exists_isFrob (h v e)
    exact ⟨v,e,g,mem_univ _,hg⟩

lemma split_event (K : Type) [Field K] [NumberField K] [IsGalois ℚ K] (p : Prime) :
    event ({1} : Finset (Gal(K/ℚ))) p ↔ Splits K p := by
  constructor
  · rintro ⟨v,hv,g,c,hg⟩
    rw [mem_singleton] at c
    subst g
    exact (splits_iff_deg hv).mpr ((isFrob_one_iff v).mp hg)
  · intro h
    have : Fact p.val.Prime := ⟨p.property⟩
    obtain ⟨v,hv⟩ := pPlaces_nonempty K p.val
    have e := mem_pPlaces_iff.mp hv
    exact ⟨v,e,1,mem_singleton_self _,(isFrob_one_iff v).mpr (h v e)⟩

#print axioms transport
#print axioms event_all
#print axioms indicator
#print axioms full_event
#print axioms split_event
end OrbArithmetic.Sharp
