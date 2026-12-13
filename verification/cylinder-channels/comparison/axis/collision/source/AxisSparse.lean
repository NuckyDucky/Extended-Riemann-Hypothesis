import AxisMean
import OrbitAny
import OrbitTogether
import AxisLayer
import CylinderCertified
import DyadicSign
import DeterminantScale

/-!
# The cylinder only needs a cofinal set of successful powers

The force and cap apply with opposite quantifiers at the same bases.
We specialize the order, grid and descent arguments of AxisRoute.
Analytic ingredients include OpenAI math, Primes and Zeta, revision
0a7d702ba75db81ba09de7600adeefcd637588c1, Apache-2.0.
-/
namespace FieldTarget.PrimePairs.AxisSparse

open Filter NumberField ArtinPrimitiveRootsConjecture MinimalCompositum PrimeHorn
open RelativeSelector FixedDottieMesh TurnReading
open OAI.NumberTheory.ExtendedRiemannHypothesis
open OAI.NumberTheory.ExtendedRiemannHypothesis.Primes
open private commutator_fixedField_isAbelian from DedekindSolvableQuotient
open private clear_at_iff from FixedDottieTwoGrid
open scoped Classical

/-- A reading at every sufficiently late power of q. -/
def DenseAt (q : ℕ) (P : ScaleParams) (p : Scale q P → Prop) : Prop :=
  ∀ᶠ k : ℕ in atTop, ∃ s : Scale q P, s.b = q ^ k ∧ p s

/-- All readings at an unbounded set of powers of q. -/
def Along (q : ℕ) (P : ScaleParams) (p : Scale q P → Prop) : Prop :=
  ∃ᶠ k : ℕ in atTop, ∀ s : Scale q P, s.b = q ^ k → p s

theorem meet {q : ℕ} {P : ScaleParams} {p r : Scale q P → Prop}
    (h : DenseAt q P p) (u : Along q P r) : ∃ s, p s ∧ r s := by
  obtain ⟨_,useAt,s,hb,hs⟩ := (Filter.Frequently.and_eventually u h).exists
  exact ⟨s,hs,useAt s hb⟩

def Signal : Prop :=
  ∀ {K : Type} [Field K] [NumberField K] {G : Type} [Fintype G] [Nonempty G]
    (j : G → Gal(K/ℚ)) {r : ℂ → ℂ},
    PrimeAnalytic (fun p => (∑ g, primeWeight (j g) p) / Fintype.card G) r
      (Module.finrank ℚ K) →
    (∀ x : ℝ, 1/2 < x → x < 1 → 0 ≤ (r x).re) →
    ∀ {z : ℂ}, 1/2 < z.re → z.re < 1 → r z ≠ 0 →
    ∃ P : ScaleParams, ∀ q : ℕ, 1 < q → DenseAt q P (fun s => ∃ g, s.Excess (j g)⁻¹)

def Control : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] [IsGalois ℚ K],
    ∃ q : ℕ, q.Prime ∧ ∀ P : ScaleParams,
      Along q P (fun s => ∀ g : Gal(K/ℚ), ¬ s.Excess g)

section
open OrbitRescale (exponent)

variable {K : Type} [Field K] [NumberField K] {G : Type} [Fintype G] [Nonempty G]

/-- Given the continuation of the mean, the physical exponent may be
chosen after the multiplier, and finitely many other labels included. -/
theorem simultaneous (schedule : ℕ → ℕ) (N : ℕ)
    (j : G → Gal(K/ℚ)) {r : ℂ → ℂ}
    (hr : PrimeAnalytic (fun p => (∑ g, primeWeight (j g) p) / Fintype.card G)
      r (Module.finrank ℚ K))
    (sign : ∀ x : ℝ, 1/2 < x → x < 1 → 0 ≤ (r x).re)
    {z : ℂ} (hl : 1/2 < z.re) (hu : z.re < 1) (hit : r z ≠ 0) :
    ∃ (A : ℕ) (P : ScaleParams), 2 ≤ A ∧ P.J = exponent A (schedule A) ∧
      OrbitTogether.Covers P.J N ∧ ∀ q : ℕ, 1 < q →
      DenseAt q P (fun s => ∃ g : G, s.Excess (j g)⁻¹) := by
  obtain ⟨B,hB,hcut⟩ := OrbitRescale.common hl
  let M := N + 2002
  obtain ⟨D,hdM,hdiv⟩ := OrbitTogether.multiple M
  let A := B * D
  have ha : 2002 ≤ A :=
    le_trans (show 2002 ≤ D by unfold M at hdM; omega) (Nat.le_mul_of_pos_left D (by omega))
  have ha' : 2 ≤ A := by omega
  let J := exponent A (schedule A)
  have hJ : 100000 ≤ J := by
    rw [show J = A * schedule A + 50*(A-1) from OrbitRescale.split ha' _]
    omega
  obtain ⟨d,hd⟩ := OrbitTogether.reindex (A := B) (by omega : 0 < D) (schedule A)
  have cutoff : 1/2 + 51/(2*(J:ℝ)+100) < z.re := by
    rw [show J = exponent B d from hd.symm]
    exact hcut d
  obtain ⟨c,hc,h⟩ := AxisMean.select (w := fun g => primeWeight (j g))
    (fun g => primeWeight_nonneg (j g)) (fun g => primeWeight_le (j g)) hr sign
    (by omega : 0 < J) cutoff hu hit
  let P : ScaleParams := ⟨J,le_trans (by decide) hJ,c,hc⟩
  refine ⟨A,P,ha',rfl,fun j hj => OrbitTogether.cover_initial hB hdM hdiv (schedule A) j (by unfold M; omega),
    fun q hq => ?_⟩
  have ht := tendsto_pow_atTop_atTop_of_one_lt hq
  filter_upwards [ht.eventually (eventually_ge_atTop 2),
    ht.eventually (h q hq),ht.eventually (OrbitAny.rounded q J hq)] with k hb hs hround
  obtain ⟨g,H,hH,hsm⟩ := hs
  obtain ⟨L,core,hL,hex⟩ := hround H _ _ hH.subset
    (primeWeight_nonneg _) (primeWeight_le _) hsm
  let s : Scale q P := ⟨q^k,(q^k)^J,k*J,hb,rfl,(pow_mul ..).symm,L,core,H,hL,hH⟩
  refine ⟨s,rfl,g,?_⟩
  rw [Scale.Excess,inv_inv]
  exact hex

theorem signal : Signal := by
  intro K _ _ G _ _ j r hr hs z hl hu hit
  obtain ⟨_,P,_,_,_,h⟩ := simultaneous (fun _ => 0) 0 j hr hs hl hu hit
  exact ⟨P,h⟩

end

open CylinderDet DeterminantBudget

def Exact {K k : Type} [Field K] [NumberField K] [Field k] (i : k →+* K) (q : ℕ) : Prop :=
  ∀ P : ScaleParams, Along q P (fun s =>
    ∀ g : Layer i, ∃ t ∈ s.H.carrier,
      height (copies (s.core.primes (t / s.X)) (count (scaleModulus s) g.val)) <
        precision K (scaleModulus s) *
          (Real.log q / Module.finrank ℚ K + (s.b : ℝ) / s.m))

theorem single (force : Signal) {K : Type} [Field K] [NumberField K]
    (g : Gal(K/ℚ)) {r : ℂ → ℂ} (h : PrimeAnalytic (primeWeight g) r (Module.finrank ℚ K))
    (hr : ∀ x : ℝ, 1/2 < x → x < 1 → 0 ≤ (r x).re)
    {z : ℂ} (hl : 1/2 < z.re) (hu : z.re < 1) (hn : r z ≠ 0) :
    ∃ P : ScaleParams, ∀ q : ℕ, 1 < q → DenseAt q P (fun s => s.Excess g⁻¹) := by
  obtain ⟨P,hP⟩ := force (fun _ : Unit => g) (r := r) (by simpa using h) hr hl hu hn
  refine ⟨P,fun q hq => ?_⟩
  filter_upwards [hP q hq] with k hk
  obtain ⟨s,hb,_,hs⟩ := hk
  exact ⟨s,hb,hs⟩

theorem lift_of_exact (force : Signal) {k : Type} [Field k] [NumberField k] (L : Type)
    [Field L] [NumberField L] [IsGalois ℚ L] (j : k →+* L)
    (hk : DedekindZetaRH k) {q : ℕ} (hq : q.Prime)
    (cap : Exact j q) : DedekindZetaRH L := by
  apply RelativeERH.from_right
  intro f hf z hl hu hz
  obtain ⟨F,hF,_⟩ := existsContinuation k
  have diff : orderPerDegree L f z - orderPerDegree k F z ≠ 0 := by
    rw [base_order_zero hF hk hl hu,sub_zero]
    exact order_detects hf hz
  let := AxisLayer.nonempty j hf hF hl diff
  let := Fintype.ofFinite (Layer j)
  have sign (x : ℝ) (ha : 1/2 < x) (hb : x < 1) : 0 ≤ (AxisLayer.residue j f F x).re := by
    rw [AxisLayer.residue,base_order_zero hF hk (z := ↑x) ha hb,sub_zero,
      ← Complex.ofReal_natCast, Complex.div_ofReal_re]
    exact div_nonneg (order_nonneg hf (z := ↑x) hb) (Nat.cast_nonneg _)
  have hit : AxisLayer.residue j f F z ≠ 0 :=
    div_ne_zero diff (by exact_mod_cast Fintype.card_pos.ne' : (Fintype.card (Layer j) : ℂ) ≠ 0)
  obtain ⟨A,often⟩ := force (fun g : Layer j => g.val)
    (AxisLayer.analytic j hf hF inferInstance) sign hl hu hit
  obtain ⟨s,⟨g,hg⟩,hs⟩ := meet (often q hq.one_lt) (cap A)
  obtain ⟨t,ht,hm⟩ := hs g
  rw [Scale.Excess, BandExcess, inv_inv] at hg
  exact ((CylinderDet.exact_scale_pass s g.val ht).mp hm).not_ge (hg t ht)

theorem matrices (cap : Control) (L : Type) [Field L] [NumberField L] [IsGalois ℚ L] :
    ∃ q : ℕ, q.Prime ∧ ∀ {k : Type} [Field k] (i : k →+* L), Exact i q := by
  obtain ⟨q,hq,h⟩ := cap L
  refine ⟨q,hq,fun {k} _ i P => ?_⟩
  apply Filter.Frequently.mono (h P)
  intro j ok s hb g
  have good := ok s hb g.val⁻¹
  rw [Scale.Excess, BandExcess, inv_inv] at good
  push Not at good
  obtain ⟨t,ht,low⟩ := good
  exact ⟨t,ht,(CylinderDet.exact_scale_pass s g.val ht).mpr low⟩

theorem lift_layer (force : Signal) (cap : Control)
    {k : Type} [Field k] [NumberField k] (L : Type)
    [Field L] [NumberField L] [IsGalois ℚ L] (j : k →+* L)
    (hk : DedekindZetaRH k) : DedekindZetaRH L := by
  obtain ⟨q,hq,h⟩ := matrices cap L
  exact lift_of_exact force L j hk hq (h j)

theorem rational (force : Signal) (cap : Control) : DedekindZetaRH ℚ := by
  obtain ⟨q,hq,test⟩ := cap ℚ
  apply RelativeERH.from_right
  intro f hf z hl hu hz
  have sign (x : ℝ) (hx : 1/2 < x) (hx' : x < 1) : 0 ≤ (-orderPerDegree ℚ f x).re := by
    have h : meromorphicZeta f x ≠ 0 := by
      rw [hf.meromorphicZeta_eq_riemannZeta (by exact_mod_cast hx'.ne)]
      exact CylinderDyadic.real_nonzero (by linarith) hx'
    have he : orderPerDegree ℚ f x = 0 := by
      simp [orderPerDegree, WithTop.untop₀_eq_zero, hf.order_ne_top,
        (hf.meromorphicNFAt x).meromorphicOrderAt_eq_zero_iff, h]
    simp [he]
  obtain ⟨A,often⟩ := single force (1 : Gal(ℚ/ℚ)) (OrbitAnalyticTurn.identity hf)
    sign hl hu (neg_ne_zero.mpr (order_detects hf hz))
  obtain ⟨_,he,hc⟩ := meet (often q hq.one_lt) (test A)
  exact hc _ he

theorem lower (force : Signal) (cap : Control) : DedekindZetaRH CommutatorField := by
  let : IsAbelianGalois ℚ (base Upper) := commutator_fixedField_isAbelian ℚ Upper
  exact lift_layer force cap CommutatorField (algebraMap ℚ CommutatorField) (rational force cap)

def One (q : ℕ) : Prop :=
  ∀ P : ScaleParams, Along q P (fun s =>
    ∃ t ∈ s.H.carrier, ∃ paint : PlaceChoices, CylinderERH.Small paint s t)

/-- Fix either turn before seeing the disk, the zero or the scale.
The lower-field order vanishes, so half the relative residue detects
the entire upper-field zero set in the right half of the strip. -/
theorem checks (force : Signal) (cap : Control) {q : ℕ} (hq : q.Prime) (h : One q) :
    CylinderCertified.Records Upper ∧ CylinderCertified.Outside Upper := by
  have prevent (g : Layer lowerInclusion) (P : ScaleParams)
      (often : DenseAt q P (fun s => s.Excess g.val⁻¹)) : False := by
    obtain ⟨s,he,hs⟩ := meet often (h P)
    obtain ⟨t,ht,paint,bound⟩ := hs
    exact (CylinderERH.reverse paint s g).mp he t ht bound
  have hk := lower force cap
  obtain ⟨g⟩ := turn_nonempty
  obtain ⟨F,hF,_⟩ := existsContinuation CommutatorField
  have stable {f : ℂ → ℂ} (hf : IsContinuation Upper f) {z : ℂ}
      (hl : 1/2 < z.re) (hu : z.re < 1) : orderPerDegree Upper f z = 0 := by
    let r (w : ℂ) := (orderPerDegree Upper f w - orderPerDegree CommutatorField F w) / 2
    have hreal (x : ℝ) (hx : 1/2 < x) (hx' : x < 1) : 0 ≤ (r x).re := by
      dsimp only [r]
      rw [base_order_zero hF hk (z := ↑x) hx hx',sub_zero,Complex.div_ofNat_re]
      exact div_nonneg (order_nonneg hf (z := ↑x) hx') (by norm_num)
    by_contra hn
    have hit : r z ≠ 0 := by simpa [r,base_order_zero hF hk hl hu] using hn
    obtain ⟨P,often⟩ := single force g.val (OrbitAnalyticTurn.turn g hf hF)
      hreal hl hu hit
    exact prevent g P (often q hq.one_lt)
  constructor
  · intro B hB N H
    apply (clear_iff_checked_grid Upper B hB N H).mp
    intro a _
    apply (clear_at_iff Upper a).mpr
    apply (nonzero_iff_two_moments Upper a).mpr
    obtain ⟨f,hf,_⟩ := existsContinuation Upper
    exact (twoPass_iff_orders hf a).mpr fun _ hz => stable hf (disk_strip hz).1 (disk_strip hz).2
  · intro f hf z hl hu _ hz
    exact order_detects hf hz (stable hf hl hu)

open SuperZeta.Moments Topology

theorem cylinder (cap : Control) : ∃ q : ℕ, q.Prime ∧ One q := by
  obtain ⟨q,hq,h⟩ := cap Upper
  obtain ⟨w,hw⟩ := observations_exist 1 one_ne_zero
  obtain ⟨N,hv⟩ := (SpireReader.uniform SpireReader.neutral_exists hw
    (e := fun _ _ => 0) (fun _ => tendsto_const_nhds)).exists
  let P : PlaceChoices := fun _ hp => chooseSexticPlaces hp
  obtain ⟨g⟩ := turn_nonempty
  refine ⟨q,hq,fun A => ?_⟩
  apply Filter.Frequently.mono (h A)
  intro j ok s hb
  have miss := ok s hb g.val⁻¹
  rw [obstruction P s g] at miss
  push Not at miss
  obtain ⟨t,ht,n,hn,hbill⟩ := miss
  have hpos := fun p (_ : p ∈ sample s t) => TurnReading.density_nonneg P p
  have rank : RankPass (sample s t) (SpireReader.observedDensity
      (fun i => SpireReader.encoded SuperZeta.UnitSpectrum.dottie w N i + 0) P) (threshold s) := by
    rw [SpireReader.restored hv P]
    exact (rankPass_iff _ _ hpos).mpr ((pass_iff _ _ hpos).mpr ⟨n,hn,hbill⟩)
  obtain ⟨r,ι,_,_,M,hr,hM,he,hb'⟩ := rank
  refine ⟨t,ht,P,(CylinderERH.small_iff P s ht).mpr ⟨r,?_⟩⟩
  have test := (bill_le_height _ _ M hM he).trans_lt hb'
  rw [SpireReader.independent hv P P] at test
  exact ⟨hr,test⟩

theorem upper (force : Signal) (cap : Control) : DedekindZetaRH Upper := by
  obtain ⟨q,hq,h⟩ := cylinder cap
  obtain ⟨grid,out⟩ := checks force cap hq h
  exact CylinderCertified.of_checks Upper grid out

theorem strip (force : Signal) (cap : Control) (F : Type) [Field F] [NumberField F] : DedekindZetaRH F := by
  apply allRH_of_twelfth_root_sextic_overfield_RH _ F
  intro L _ _ _ root incl
  exact lift_layer force cap L (upperEmbedding L root incl).toRingHom (upper force cap)

theorem conclusion (force : Signal) (cap : Control) : _root_.ExtendedRiemannHypothesis.Statement := by
  intro F _ _
  obtain ⟨f,hf,_⟩ := existsContinuation F
  refine ⟨f,hf.entire,hf.eqOn,fun z hp hz => ?_⟩
  rcases lt_or_ge z.re 1 with hu|hu
  · have hne : z ≠ 1 := by rintro rfl; simp at hu
    exact strip force cap F _ (continuation_dedekind hf) z hp hu ((meromorphicZeta_zero_iff hne).mpr hz)
  · exact (AxisLayer.right hf hu hz).elim

end FieldTarget.PrimePairs.AxisSparse

#print axioms FieldTarget.PrimePairs.AxisSparse.meet
#print axioms FieldTarget.PrimePairs.AxisSparse.simultaneous
#print axioms FieldTarget.PrimePairs.AxisSparse.signal
#print axioms FieldTarget.PrimePairs.AxisSparse.single
#print axioms FieldTarget.PrimePairs.AxisSparse.lift_of_exact
#print axioms FieldTarget.PrimePairs.AxisSparse.matrices
#print axioms FieldTarget.PrimePairs.AxisSparse.lift_layer
#print axioms FieldTarget.PrimePairs.AxisSparse.rational
#print axioms FieldTarget.PrimePairs.AxisSparse.lower
#print axioms FieldTarget.PrimePairs.AxisSparse.checks
#print axioms FieldTarget.PrimePairs.AxisSparse.cylinder
#print axioms FieldTarget.PrimePairs.AxisSparse.upper
#print axioms FieldTarget.PrimePairs.AxisSparse.strip
#print axioms FieldTarget.PrimePairs.AxisSparse.conclusion
