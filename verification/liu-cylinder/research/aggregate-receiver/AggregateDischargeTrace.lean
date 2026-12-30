import Mathlib.NumberTheory.LSeries.RiemannZeta
import AggregateReceiver
import OrbitSpread
import OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Gaussian.Proof
import OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Round.Proof
import OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.FrobZeta
import OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Zeta
import OAI.NumberTheory.ExtendedRiemannHypothesis.Zeta.Continuation

/-!
# Discharging the aggregate receiver's hypotheses in one Lean 4.37 environment

Independent ERH work, 25 December 2026.

* `selectionEngine` uses `FieldTarget.OrbitSpread.selects` (revision-work HEAD, ours, built
  here for 4.37) and OpenAI's `Gaussian.explicit` (upstream 0a7d702, built here for 4.37).
* `roundStatement` is OpenAI's `round_statement` (upstream 0a7d702, built here for 4.37).
* `orderIdentity_of_baseRH` re-proves `NonidentityResidues.sum_eq_order` with the Riemann
  hypothesis for the abelian base field `K^{[G,G]}` as an explicit hypothesis, in place of the
  pinned `alpoge_base_rh`. The private residue lemma and the two residue sums are copied from
  `CommutatorSelect` and `CommutatorSums` (revision-work HEAD); the first is adapted from OpenAI's
  `Primes/Theorem.lean`, Apache-2.0.

What remains as hypotheses: `FrobAnalytic K` (OpenAI's `frobAnalytic`, Chebotarev strength; its
class field theory closure of 48 modules is not built here) and `BaseRH K` (the abelian layer).
-/

noncomputable section
namespace AggregateReceiver
open Filter OAI.NumberTheory.ExtendedRiemannHypothesis OAI.NumberTheory.ExtendedRiemannHypothesis.Primes
open scoped ComplexConjugate Classical

theorem selectionEngine : SelectionEngine := by
  intro G _ w r d hr hmain hconj hreal hpole
  exact FieldTarget.OrbitSpread.selects (Gaussian.explicit hr) hmain hconj hreal hpole

theorem roundStatement : RoundStatement := round_statement

section Order
variable {K : Type} [Field K] [NumberField K] [IsGalois ℚ K]

/-- The fixed field of the derived subgroup, as in `FieldTarget.PrimePairs.base`. -/
abbrev base (K : Type) [Field K] [NumberField K] : IntermediateField ℚ K :=
  IntermediateField.fixedField (commutator Gal(K/ℚ))

/-- The Riemann hypothesis for the abelian base field. This is `DedekindZetaRH (base K)` with
`IsDedekindZeta` unfolded (formal-conjectures `bcb1cdc`, Apache-2.0, as reproduced in the
project's `FieldTarget.lean`), so `alpoge_base_rh K` inhabits it unchanged. -/
def BaseRH (K : Type) [Field K] [NumberField K] : Prop :=
  ∀ Z : ℂ → ℂ, (DifferentiableOn ℂ Z {1}ᶜ ∧ ∀ s : ℂ, 1 < s.re → Z s = NumberField.dedekindZeta (base K) s) →
    ∀ s : ℂ, 0 < s.re → s.re < 1 → Z s = 0 → s.re = 1 / 2

omit [IsGalois ℚ K] in
theorem residue_full_field [Fintype Gal(K/ℚ)] (r : Gal(K/ℚ) → ℂ) :
    (∑ g, if ∀ x : K, g x = x then r g else 0) = r 1 := by
  rw [Finset.sum_eq_single (1 : Gal(K/ℚ))]
  · simp
  · intro g _ hg
    exact ite_eq_right fun h => hg (AlgEquiv.ext h)
  · simp

omit [IsGalois ℚ K] in
theorem residue_abelian_base [Fintype Gal(K/ℚ)] (r : Gal(K/ℚ) → ℂ)
    [Fintype (commutator Gal(K/ℚ))] :
    (∑ g, if ∀ x : base K, g (x : K) = (x : K) then r g else 0) =
      ∑ g : commutator Gal(K/ℚ), r g := by
  let H := commutator Gal(K/ℚ)
  have hmem (g : Gal(K/ℚ)) : (∀ x : base K, g (x : K) = (x : K)) ↔ g ∈ H := by
    conv_rhs => rw [← IntermediateField.fixingSubgroup_fixedField H,
      IntermediateField.mem_fixingSubgroup_iff]
    exact ⟨fun h x hx => h ⟨x,hx⟩, fun h x => h x x.property⟩
  simp_rw [hmem]
  rw [← Finset.sum_filter]
  exact Finset.sum_subtype (p := fun g => g ∈ H) _ (by simp) r

theorem residue_sum_zero_iff [Fintype Gal(K/ℚ)] {k : Type} [Field k] [NumberField k]
    {r : Gal(K/ℚ) → ℂ → ℂ}
    (hr : ∀ g, PrimeAnalytic (primeWeight g) (r g) (Module.finrank ℚ K))
    (i : k →+* K) {f : ℂ → ℂ} (hf : IsContinuation k f)
    {z : ℂ} (hz : 1 / 2 < z.re) :
    (∑ g, if ∀ x, g (i x) = i x then r g z else 0) = 0 ↔ meromorphicZeta f z ≠ 0 := by
  have h := congrArg (· = 0) ((frobZeta i hr).unique (zeta_hasResidues hf) hz)
  have hd : Module.finrank ℚ k ≠ 0 := Module.finrank_pos.ne'
  simpa [hd, WithTop.untop₀_eq_zero, hf.order_ne_top,
    (hf.meromorphicNFAt z).meromorphicOrderAt_eq_zero_iff, eq_iff_iff] using h

/-- `sum_eq_order`, with RH for the abelian base as an explicit hypothesis. -/
theorem orderIdentity_of_baseRH (hbase : BaseRH K) : OrderIdentity K := by
  intro _ _ r hr f hf z hl hu
  let H := commutator Gal(K/ℚ)
  let : Fintype H := Fintype.ofFinite H
  obtain ⟨G, hG, -⟩ := existsContinuation (base K)
  have hbase' : DifferentiableOn ℂ (meromorphicZeta G) {1}ᶜ ∧
      ∀ s : ℂ, 1 < s.re → meromorphicZeta G s = NumberField.dedekindZeta (base K) s :=
    ⟨fun _ hs => (hG.analyticAt hs).differentiableAt.differentiableWithinAt,
      fun _ hs => hG.meromorphicZeta_eq hs⟩
  have hn : meromorphicZeta G z ≠ 0 := fun h =>
    hl.ne' (hbase _ hbase' z (by linarith) hu h)
  have hfix := (residue_sum_zero_iff hr (base K).val.toRingHom hG hl).mpr hn
  have hsum : ∑ g : H, r g.val z = 0 :=
    (residue_abelian_base (K := K) (fun g => r g z)).symm.trans hfix
  let T := Finset.univ.filter (fun g : Gal(K/ℚ) => g ∈ H)
  have hT : (∑ g ∈ T, r g z) = 0 :=
    (Finset.sum_subtype (p := fun g => g ∈ H) T (by simp [T]) (fun g => r g z)).trans hsum
  have hs : (∑ g ∈ T.erase 1, r g z) = ∑ g : S K, r g.val z :=
    Finset.sum_subtype (p := fun g => g ∈ H ∧ g ≠ 1) (T.erase 1) (by simp [T, and_comm])
      (fun g => r g z)
  rw [← Finset.add_sum_erase T _ (show (1 : Gal(K/ℚ)) ∈ T by simp [T]), hs] at hT
  have hid := (frobZeta (RingHom.id K) hr).unique (zeta_hasResidues hf) hl
  change (Module.finrank ℚ K : ℂ) * (∑ g, if ∀ x : K, g x = x then r g z else 0) = _ at hid
  rw [residue_full_field (K := K) (fun g => r g z)] at hid
  have hd : (Module.finrank ℚ K : ℂ) ≠ 0 := by exact_mod_cast Module.finrank_pos.ne'
  apply (eq_div_iff hd).mpr
  rw [eq_neg_of_add_eq_zero_right hT, neg_mul, mul_comm, hid, neg_neg]

/-- **Aggregate receiver, discharged.** With OpenAI's Chebotarev-strength `FrobAnalytic K` and
RH for the abelian base, no aggregate excess forces `ζ_K` to have no zero in the open right
half-strip. -/
theorem zero_free_of_aggregate_base (ha : FrobAnalytic K) (hbase : BaseRH K)
    (h : AggregateNoExcess K) {f : ℂ → ℂ} (hf : IsContinuation K f) {z : ℂ}
    (hl : 1 / 2 < z.re) (hu : z.re < 1) : f z ≠ 0 :=
  zero_free_of_aggregate selectionEngine roundStatement ha (orderIdentity_of_baseRH hbase) h
    hf hl hu

end Order

#print axioms selectionEngine
#print axioms roundStatement
#print axioms orderIdentity_of_baseRH
#print axioms zero_free_of_aggregate_base

end AggregateReceiver

/-! ## Declaration walk (appended for the dependency check only) -/

open Lean Elab Command in
def DischargeTrace.walk (env : Environment) (roots : Array Name) : NameSet := Id.run do
  let mut seen : NameSet := {}
  let mut todo := roots
  while !todo.isEmpty do
    let n := todo.back!
    todo := todo.pop
    if seen.contains n then continue
    seen := seen.insert n
    if let some ci := env.find? n then
      for c in ci.type.getUsedConstants do todo := todo.push c
      if let some v := ci.value? (allowOpaque := true) then
        for c in v.getUsedConstants do todo := todo.push c
      if let .inductInfo ii := ci then
        for c in ii.ctors do todo := todo.push c
  return seen

def DischargeTrace.forbidden : List String :=
  ["Transcendence.Tensor", "ExtendedRiemannHypothesis.Activation",
   "ExtendedRiemannHypothesis.Price", "ExtendedRiemannHypothesis.TensorRate",
   "Reflection.Mirror", "SpectralPrice", "Recovery", "Rooted", "AxisBarrier",
   "AxisMirror", "AxisRecurring", "AxisGrowth", "GreenGridMatrix", "matrix_obstruction",
   "DerivedComparisonERH", "field_rh", "RiemannHypothesis"]

open Lean Elab Command in
#eval show CommandElabM Unit from do
  let env ← getEnv
  let moduleOf (n : Name) : String :=
    match env.getModuleIdxFor? n with
    | some i => toString (env.header.moduleNames[i.toNat]!)
    | none => "(this file)"
  let mathlibLike (s : String) := s.startsWith "Mathlib" || s.startsWith "Init" ||
    s.startsWith "Lean" || s.startsWith "Std" || s.startsWith "Batteries" ||
    s.startsWith "Aesop" || s.startsWith "Qq" || s.startsWith "Plausible"
  let dedup (l : List String) : List String :=
    (l.foldl (fun (acc : List String) m => if acc.contains m then acc else m :: acc) []).mergeSort
      (fun a b => decide (a ≤ b))
  let mut report : Array String := #[]
  let mut allLines : Array String := #[]
  for root in #[``AggregateReceiver.selectionEngine, ``AggregateReceiver.roundStatement,
      ``AggregateReceiver.orderIdentity_of_baseRH, ``AggregateReceiver.zero_free_of_aggregate_base] do
    let all := (DischargeTrace.walk env #[root]).toList
    let mods := all.map moduleOf
    let pairs := all.zip mods
    let project := pairs.filter fun (_, m) => !mathlibLike m
    let strip (s : String) : String :=
      String.intercalate "ERH_NS" (s.splitOn "ExtendedRiemannHypothesis")
    let hits := (all.map toString).filter fun s =>
      DischargeTrace.forbidden.any fun f => ((strip s).splitOn f).length > 1
    let rh := all.contains ``RiemannHypothesis
    let projMods := dedup (project.map (·.2))
    let oaiMods := projMods.filter (·.startsWith "OAI")
    let ownMods := projMods.filter fun m => !m.startsWith "OAI"
    report := report.push s!"{root}: constants {all.length}, outside Mathlib/core {project.length}, \
      modules outside Mathlib/core {projMods.length} (OAI {oaiMods.length}, other {ownMods.length}), \
      forbidden-name hits {hits.length} {hits.take 10}"
    report := report.push s!"  Mathlib RiemannHypothesis reached: {rh}"
    report := report.push s!"  OAI modules: {oaiMods}"
    report := report.push s!"  non-OAI modules: {ownMods}"
    allLines := allLines ++ (project.map fun (n, m) => s!"{root} {m} {n}").toArray
  IO.FS.writeFile "~/ERH-Link/independent-erh-master/lean/AggregateDischarge-names.txt"
    (String.intercalate "\n" allLines.toList)
  logInfo (String.intercalate "\n" report.toList)
