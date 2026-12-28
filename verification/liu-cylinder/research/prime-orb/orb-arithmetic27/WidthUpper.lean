import WidthCuts

/-! ## The upper bound for closed bands, including shared endpoints -/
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

lemma Good.closed (h : Good K s) {X Y : ℝ} (hx : base s ≤ X) (hy : X ≤ Y)
    (g : Gal(K/ℚ)) :
    (∑ p ∈ segment (log X) (log Y), ordinary g p) ≤
      (log Y-log X)/Module.finrank ℚ K + toll s := by
  have x := (base_pos s).trans_le hx
  have y := x.trans_le hy
  apply le_of_forall_pos_le_add
  intro ε hε
  let Z := exp (log Y + ε)
  have yz : Y < Z := (log_lt_iff_lt_exp y).mp (lt_add_of_pos_right _ hε)
  have sub : segment (log X) (log Y) ⊆ betweenPrimes X Z := by
    intro p hp
    obtain ⟨hl,hr⟩ := mem_segment.mp hp
    exact (between_iff x (y.trans yz)).mpr
      ⟨(log_le_log_iff x (ppos p)).mp hl,((log_le_log_iff (ppos p) y).mp hr).trans_lt yz⟩
  have cap := (abs_le.mp (h X Z hx (hy.trans yz.le) g)).2
  rw [show log Z = log Y+ε from log_exp _,show log Y+ε-log X= log Y-log X+ε by ring,
    add_div] at cap
  have d : (1:ℝ) ≤ Module.finrank ℚ K := by
    exact_mod_cast (show 0 < Module.finrank ℚ K from Module.finrank_pos)
  refine (sum_le_sum_of_subset_of_nonneg sub (fun p _ _ => ordinary_nonneg g p)).trans ?_
  linarith only [cap,div_le_self hε.le d]

lemma union_sum {ι : Type} (I : Finset ι) (S : ι → Finset Nat.Primes)
    {w : Nat.Primes → ℝ} (h : ∀ p, 0 ≤ w p) :
    ∑ p ∈ I.biUnion S, w p ≤ ∑ i ∈ I, ∑ p ∈ S i, w p := by
  induction I using Finset.induction_on with
  | empty => simp
  | @insert a I ha ih =>
    rw [biUnion_insert,sum_insert ha]
    have both : (∑ p ∈ S a ∪ I.biUnion S, w p) + (∑ p ∈ S a ∩ I.biUnion S, w p) =
        (∑ p ∈ S a, w p) + ∑ p ∈ I.biUnion S, w p := Finset.sum_union_inter
    have nonneg : 0 ≤ ∑ p ∈ S a ∩ I.biUnion S, w p := sum_nonneg (fun p _ => h p)
    linarith only [both,nonneg,ih]

lemma Good.upper (h : Good K s) (T : Band)
    (sub : T.carrier ⊆ Set.Icc (1 / (s.b:ℝ)) (s.b:ℝ))
    {x : ℝ} (hx : 0 < x) (hi : x ≤ s.b / s.X) (g : Gal(K/ℚ)) :
    T.weight x (ordinary g) ≤ T.logLength / Module.finrank ℚ K + T.card * toll s := by
  let S := fun i : ℝ × ℝ => segment (log (i.1/x)) (log (i.2/x))
  have inc : T.primes x ⊆ T.intervals.biUnion S := by
    intro p hp
    obtain ⟨i,mem,hl,hr⟩ := T.mem_carrier.mp (T.mem_primes.mp hp)
    refine mem_biUnion.mpr ⟨i,mem,mem_segment.mpr ⟨?_,?_⟩⟩
    · exact log_le_log (div_pos (T.pos i mem) hx) ((div_le_iff₀' hx).mpr hl)
    · exact log_le_log (ppos p) ((le_div_iff₀' hx).mpr hr)
  refine (sum_le_sum_of_subset_of_nonneg inc (fun p _ _ => ordinary_nonneg g p)).trans
    ((union_sum _ _ (ordinary_nonneg g)).trans ?_)
  rw [Band.logLength,Finset.sum_div,Band.card,← nsmul_eq_mul,← Finset.sum_const,
    ← Finset.sum_add_distrib]
  refine sum_le_sum fun i mem => ?_
  have low := (sub (T.interval_subset mem (Set.left_mem_Icc.mpr (T.lt i mem).le))).1
  have a := T.pos i mem
  have b := a.trans (T.lt i mem)
  have e := h.closed (base_le hx hi low) (div_le_div_of_nonneg_right (T.lt i mem).le hx.le) g
  rw [show log (i.2/x)-log (i.1/x) = log i.2-log i.1 by
    rw [log_div b.ne' hx.ne',log_div a.ne' hx.ne']; ring] at e
  exact e

#print axioms Good.closed
#print axioms Good.upper
end OrbArithmetic.Peak
