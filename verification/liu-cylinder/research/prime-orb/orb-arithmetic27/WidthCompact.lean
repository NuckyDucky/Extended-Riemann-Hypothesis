import WidthFew
import WidthRealize
import WidthInterchange

/-! ## Uniform selection with one interval per prime at most -/
noncomputable section
namespace OrbArithmetic.Peak
open Filter Real Finset NumberField
open OAI.NumberTheory.ExtendedRiemannHypothesis Primes
open OrbArithmetic.Points OrbArithmetic.Sharp OrbArithmetic.Varying
open scoped Classical Topology
set_option maxHeartbeats 1000000
set_option maxRecDepth 6000
set_option linter.concreteInstances false

variable {K : Type} [Field K] [NumberField K] {q : ℕ} {sa : ScaleParams} {s : Scale q sa}

open OrbArithmetic.Sampling

lemma regular_equal {b m : ℕ} {T C U : Band} (reg : RegularL b m q T C)
    (small : U.card ≤ T.card) (eq : U.carrier = T.carrier) :
    RegularL b m q U C := by
  have lg : U.logLength = T.logLength := by rw [← real_logs,← real_logs T,logs,logs,eq]
  refine ⟨by rw [eq];exact reg.subset,small.trans reg.card_le,
    ⟨?_,lg.trans reg.fundamental.length⟩,by rw [eq];exact reg.core_subset,
    ?_,reg.core_length⟩
  · rw [Band.Covers,eq]
    exact reg.fundamental.covers
  · intro x hx y hy
    rw [eq]
    exact reg.buffer x hx y hy

lemma same_primes {U T : Band} (eq : U.carrier = T.carrier) (x : ℝ) :
    U.primes x = T.primes x := by
  ext p
  rw [Band.mem_primes,Band.mem_primes,eq]

theorem compact_selection (s : Scale q sa) (hq : q.Prime) (S : Finset Nat.Primes)
    (sub : S ⊆ span s) :
    ∃ t : Scale q sa, t.b = s.b ∧ t.m = s.m ∧ t.H = s.H ∧ t.L.card ≤ t.m^3 ∧
      Reads t S ∧ t.L.card ≤ max 1 (span s).card := by
  obtain ⟨F,hq',hb,hz,hd⟩ := parameters s hq
  have d := hd.trans_le (high_le s)
  have tgt (p : Nat.Primes) : F.Target p ↔ p ∈ span s := by
    have b : 0 < (s.b:ℝ) := by exact_mod_cast s.b_pos
    have eq : s.X/s.b = (low s:ℝ) := by rw [← low_eq]; field_simp
    rw [mem_span,Frame.Target,InRange,eq,hz,hd,← high_eq]
    exact_mod_cast Iff.rfl
  obtain ⟨T,C,r,count,read,small⟩ := Frame.enough (fun p => (tgt p).mp) s.m_ge
    (hb.trans_le s.b_le_m) d (fun p => p ∈ S)
  obtain ⟨U,le,eq,starts⟩ := compress T
  rw [hb,hq'] at r
  have reg := regular_equal r le eq
  refine ⟨{s with L := U,core := C,regL := reg},rfl,rfl,rfl,
    le.trans count,?_,small U starts⟩
  intro u hu
  change U.primes (u/s.X) = S ∧ C.primes (u/s.X) = S
  rw [same_primes eq]
  have d' : (F.q:ℝ)*F.D = s.b*s.X := by rw [← high_eq];exact_mod_cast hd
  have n : F.Near u := by unfold Frame.Near;rw [d'];exact hu
  have both (p : Nat.Primes) :
      (p ∈ T.primes (u/s.X) ↔ p ∈ S) ∧ (p ∈ C.primes (u/s.X) ↔ p ∈ S) := by
    have e : F.Target p ∧ p ∈ S ↔ p ∈ S :=
      and_iff_right_of_imp (fun hp => (tgt p).mpr (sub hp))
    have h := read u n p
    rw [Frame.atPrime,hb,hz,low_eq] at h
    rw [T.mem_primes,C.mem_primes]
    exact ⟨h.1.trans e,h.2.trans e⟩
  exact ⟨Finset.ext fun p => (both p).1,Finset.ext fun p => (both p).2⟩

#print axioms regular_equal
#print axioms compact_selection
end OrbArithmetic.Peak
