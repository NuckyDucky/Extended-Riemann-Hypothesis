import Mathlib.NumberTheory.LSeries.RiemannZeta
import OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Excess
import OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Round.Statement
import OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.FrobZeta
import OAI.NumberTheory.ExtendedRiemannHypothesis.Zeta.Continuation

/-!
# The aggregate one-sided receiver

Independent ERH work, 25 December 2026.

Route B (`DerivedReceiver.field_of_test`) asks for no excess in *each* nonidentity element of
the derived subgroup. Its proof only ever uses the *sum* of their residues, which equals a
nonnegative zero multiplicity (`NonidentityResidues.sum_eq_order`). This file replaces the
per-class test by one test on the *average* of the derived nonidentity prime weights.

The theorem is `zero_free_of_aggregate`. If there is no aggregate band excess, the continuation
of `ζ_K` has no zero with `1/2 < Re z < 1`. Three earlier results are named as hypotheses, in
the exact form in which they are already kernel-checked (revision-work 2ff8ef7e, older
toolchain), because their modules are not compiled for Lean 4.37 here:

* `SelectionEngine`: `FieldTarget.OrbitSpread.selects` composed with OpenAI's
  `Gaussian.explicit`;
* `RoundStatement`: OpenAI's own proposition, proved there as `round_statement`;
* `OrderIdentity K`: the conclusion of `FieldTarget.PrimePairs.NonidentityResidues.sum_eq_order`.
  This is where the abelian base enters (`alpoge_base_rh`, the Dirichlet pin).

`FrobAnalytic K` is OpenAI's `frobAnalytic`.
-/

noncomputable section
namespace AggregateReceiver
open Filter Real
open OAI.NumberTheory.ExtendedRiemannHypothesis OAI.NumberTheory.ExtendedRiemannHypothesis.Primes
open scoped ComplexConjugate

/-- The selection engine with `PrimeAnalytic` inputs. -/
def SelectionEngine : Prop :=
  ∀ {G : Type} [Fintype G] {w : G → Nat.Primes → ℝ} {r : G → ℂ → ℂ} {d : ℕ},
    (∀ g, PrimeAnalytic (w g) (r g) d) →
    (∀ g, r g 1 = 1 / (d : ℂ)) →
    (∀ g (z : ℂ), 1 / 2 < z.re → r g (conj z) = conj (r g z)) →
    (∀ x : ℝ, 1 / 2 < x → x < 1 → 0 ≤ (∑ g, r g x).re) →
    (∃ (g : G) (z : ℂ), 1 / 2 < z.re ∧ z.re < 1 ∧ r g z ≠ 0) →
    ∀ᶠ J : ℕ in atTop, ∀ q : ℕ, 1 < q →
      ∃ g c, 0 < c ∧ ∀ᶠ b : ℕ in atTop,
        ∃ H, RegularH b (b ^ J) c H ∧ Smoothed b (b ^ J) q H d (w g)

section Average
variable {ι : Type} [Fintype ι]

/-- Average of a finite family of prime weights. -/
def avgW (w : ι → Nat.Primes → ℝ) (p : Nat.Primes) : ℝ :=
  (Fintype.card ι : ℝ)⁻¹ * ∑ i, w i p

/-- Average of the corresponding residue functions. -/
def avgR (r : ι → ℂ → ℂ) (z : ℂ) : ℂ :=
  (Fintype.card ι : ℂ)⁻¹ * ∑ i, r i z

theorem hasResidues_avg {w : ι → Nat.Primes → ℝ} {r : ι → ℂ → ℂ}
    (h : ∀ i, HasResidues (fun p => (w i p : ℂ)) (r i)) :
    HasResidues (fun p => (avgW w p : ℂ)) (avgR r) := by
  choose F hF using h
  refine ⟨fun s => (Fintype.card ι : ℂ)⁻¹ * ∑ i, F i s, fun z hz => ?_, fun z hz => ?_⟩
  · have e : (fun s => (Fintype.card ι : ℂ)⁻¹ * ∑ i, F i s - avgR r z / (s - z)) =
        fun s => (Fintype.card ι : ℂ)⁻¹ * ∑ i, (F i s - r i z / (s - z)) := by
      funext s
      rw [avgR, Finset.sum_sub_distrib, ← Finset.sum_div]
      ring
    rw [e]
    exact analyticAt_const.mul (Finset.analyticAt_fun_sum _ fun i _ => (hF i).1 z hz)
  · refine ⟨?_, ?_⟩
    · simp [avgR, fun i => ((hF i).2 z hz).1]
    · have hs := (hasSum_sum (s := Finset.univ) fun i _ => ((hF i).2 z hz).2).mul_left
        ((Fintype.card ι : ℂ)⁻¹)
      convert hs using 1
      funext p
      simp only [avgW]
      push_cast
      simp only [Finset.mul_sum, Finset.sum_mul, mul_assoc]

theorem primeAnalytic_avg [Nonempty ι] {w : ι → Nat.Primes → ℝ} {r : ι → ℂ → ℂ} {d : ℕ}
    (h : ∀ i, PrimeAnalytic (w i) (r i) d) : PrimeAnalytic (avgW w) (avgR r) d where
  hasResidues := hasResidues_avg fun i => (h i).hasResidues
  boundary z hz := by
    have hn : (Fintype.card ι : ℂ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
    simp only [avgR, fun i => (h i).boundary z hz, Finset.sum_const, Finset.card_univ,
      nsmul_eq_mul]
    split_ifs <;> field_simp
  nonneg p := mul_nonneg (by positivity) (Finset.sum_nonneg fun i _ => (h i).nonneg p)
  le p := by
    have hn : (0:ℝ) < Fintype.card ι := by exact_mod_cast Fintype.card_pos
    unfold avgW
    rw [inv_mul_le_iff₀ hn]
    calc ∑ i, w i p ≤ ∑ _i : ι, Real.log p.val / p.val :=
          Finset.sum_le_sum fun i _ => (h i).le p
      _ = _ := by simp [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

theorem re_avgR (r : ι → ℂ → ℂ) (z : ℂ) :
    (avgR r z).re = (Fintype.card ι : ℝ)⁻¹ * (∑ i, r i z).re := by
  have e : ((Fintype.card ι : ℂ))⁻¹ = (((Fintype.card ι : ℝ)⁻¹ : ℝ) : ℂ) := by push_cast; rfl
  rw [avgR, e, Complex.re_ofReal_mul]

/-- **Aggregate selection.** A finite family whose real-axis residue sum has nonnegative real
part, and whose residue sum is nonzero somewhere in the open right half-strip, has frequent
band excess in its *average* weight, at every base `q > 1`. -/
theorem aggregate_excess (sel : SelectionEngine) (round : RoundStatement) [Nonempty ι]
    {w : ι → Nat.Primes → ℝ} {r : ι → ℂ → ℂ} {d : ℕ}
    (hr : ∀ i, PrimeAnalytic (w i) (r i) d)
    (hpos : ∀ x : ℝ, 1 / 2 < x → x < 1 → 0 ≤ (∑ i, r i x).re)
    {ρ : ℂ} (hl : 1 / 2 < ρ.re) (hu : ρ.re < 1) (hρ : ∑ i, r i ρ ≠ 0)
    (q : ℕ) (hq : 1 < q) :
    ∃ P : ScaleParams, ∃ᶠ s in Scale.large q P,
      BandExcess s.b s.m q s.H s.core d (avgW w) := by
  have hA := primeAnalytic_avg hr
  have hn : (Fintype.card ι : ℂ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have hs := sel (G := Unit) (w := fun _ => avgW w) (r := fun _ => avgR r) (d := d)
    (fun _ => hA) (fun _ => by rw [hA.boundary 1 (by simp), if_pos rfl])
    (fun _ z hz => hA.conj hz)
    (fun x hx hx' => by
      simp only [Finset.univ_unique, Finset.sum_singleton]
      rw [re_avgR]
      exact mul_nonneg (by positivity) (hpos x hx hx'))
    ⟨(), ρ, hl, hu, by simp only [avgR]; exact mul_ne_zero (inv_ne_zero hn) hρ⟩
  obtain ⟨J, hJ, h⟩ := ((eventually_ge_atTop 100000).and hs).exists
  obtain ⟨-, c, hc, h⟩ := h q hq
  refine ⟨⟨J, hJ, c, hc⟩, ?_⟩
  rw [Scale.large, frequently_comap, frequently_atTop]
  intro b₀
  obtain ⟨t, ⟨⟨h₀, h₂⟩, H, hH, hsm⟩, hround⟩ :=
    ((tendsto_pow_atTop_atTop_of_one_lt hq).eventually <|
      (((eventually_ge_atTop b₀).and (eventually_ge_atTop 2)).and h).and
        (round q J hq hJ)).exists
  obtain ⟨L, core, hL, hex⟩ := hround H _ _ hH.subset hA.nonneg hA.le hsm
  exact ⟨_, h₀, ⟨_, _, t * J, h₂, rfl, (pow_mul ..).symm, L, core, H, hL, hH⟩, rfl, hex⟩

end Average

section Field
variable {K : Type} [Field K] [NumberField K] [IsGalois ℚ K]

/-- Nonidentity elements of the derived subgroup. -/
abbrev S (K : Type) [Field K] [NumberField K] :=
  {g : Gal(K/ℚ) // g ∈ commutator Gal(K/ℚ) ∧ g ≠ 1}

/-- The conclusion of `NonidentityResidues.sum_eq_order` (revision-work 2ff8ef7e), verbatim. -/
def OrderIdentity (K : Type) [Field K] [NumberField K] : Prop :=
  ∀ [Fintype Gal(K/ℚ)] [Fintype (S K)] {r : Gal(K/ℚ) → ℂ → ℂ},
    (∀ g, PrimeAnalytic (primeWeight g) (r g) (Module.finrank ℚ K)) →
    ∀ {f : ℂ → ℂ}, IsContinuation K f → ∀ {z : ℂ}, 1 / 2 < z.re → z.re < 1 →
      (∑ g : S K, r g.val z) =
        ((meromorphicOrderAt (meromorphicZeta f) z).untop₀ : ℂ) / (Module.finrank ℚ K : ℂ)

/-- Average prime weight of the nonidentity derived elements. -/
def derivedAverage (K : Type) [Field K] [NumberField K] : Nat.Primes → ℝ :=
  letI : Fintype (S K) := Fintype.ofFinite _
  avgW (fun g : S K => primeWeight g.val)

/-- **The aggregate test.** One base `q`; for every parameter set, eventually no band excess
in the average derived nonidentity weight. -/
def AggregateNoExcess (K : Type) [Field K] [NumberField K] : Prop :=
  ∃ q : ℕ, 1 < q ∧ ∀ P : ScaleParams, ∀ᶠ s in Scale.large q P,
    ¬ BandExcess s.b s.m q s.H s.core (Module.finrank ℚ K) (derivedAverage K)

/-- **Aggregate receiver.** No aggregate excess forces the continuation of `ζ_K` to have no
zero in the open right half-strip. -/
theorem zero_free_of_aggregate (sel : SelectionEngine) (round : RoundStatement)
    (ha : FrobAnalytic K) (hord : OrderIdentity K) (h : AggregateNoExcess K)
    {f : ℂ → ℂ} (hf : IsContinuation K f) {z : ℂ} (hl : 1 / 2 < z.re) (hu : z.re < 1) :
    f z ≠ 0 := by
  classical
  intro hz
  letI : Fintype Gal(K/ℚ) := Fintype.ofFinite _
  letI : Fintype (S K) := Fintype.ofFinite _
  choose r hr using ha
  have hd : Module.finrank ℚ K ≠ 0 := Module.finrank_pos.ne'
  have hne : (∑ g : S K, r g.val z) ≠ 0 := by
    rw [hord hr hf hl hu]
    simp [hd, WithTop.untop₀_eq_zero, hf.order_ne_top,
      (hf.meromorphicNFAt z).meromorphicOrderAt_eq_zero_iff, meromorphicZeta, hz]
  have hpos (x : ℝ) (hx : 1 / 2 < x) (hx' : x < 1) : 0 ≤ (∑ g : S K, r g.val x).re := by
    rw [hord hr hf (z := (x : ℂ)) (by simpa using hx) (by simpa using hx')]
    have h1 : (x : ℂ) ≠ 1 := by
      intro e; have := congrArg Complex.re e; simp at this; linarith
    have ho := WithTop.untop₀_nonneg.mpr (hf.analyticAt h1).meromorphicOrderAt_nonneg
    rw [← Complex.ofReal_intCast, ← Complex.ofReal_natCast, ← Complex.ofReal_div,
      Complex.ofReal_re]
    exact div_nonneg (by exact_mod_cast ho) (by positivity)
  rcases isEmpty_or_nonempty (S K) with hS | hS
  · exact hne (by simp)
  obtain ⟨q, hq, hno⟩ := h
  obtain ⟨P, hfreq⟩ := aggregate_excess (ι := S K) sel round
    (w := fun g => primeWeight g.val) (r := fun g => r g.val) (fun g => hr g.val)
    hpos hl hu hne q hq
  obtain ⟨s, hs1, hs2⟩ := ((hno P).and_frequently hfreq).exists
  exact hs1 hs2

end Field

#print axioms aggregate_excess
#print axioms zero_free_of_aggregate

end AggregateReceiver

/-! ## Declaration walk (appended for the dependency check only) -/

open Lean Elab Command in
def AggregateTrace.walk (env : Environment) (roots : Array Name) : NameSet := Id.run do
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

def AggregateTrace.forbidden : List String :=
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
  for root in #[``AggregateReceiver.aggregate_excess, ``AggregateReceiver.zero_free_of_aggregate] do
    let all := (AggregateTrace.walk env #[root]).toList
    let mods := all.map moduleOf
    let pairs := all.zip mods
    let project := pairs.filter fun (_, m) => !mathlibLike m
    let strip (s : String) : String :=
      String.intercalate "ERH_NS" (s.splitOn "ExtendedRiemannHypothesis")
    let hits := (all.map toString).filter fun s =>
      AggregateTrace.forbidden.any fun f => ((strip s).splitOn f).length > 1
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
  IO.FS.writeFile "~/ERH-Link/independent-erh-master/lean/AggregateReceiver-names.txt"
    (String.intercalate "\n" allLines.toList)
  logInfo (String.intercalate "\n" report.toList)
