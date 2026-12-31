import DedekindDiscriminant23DottieReading
import OAI.NumberTheory.ExtendedRiemannHypothesis.DedekindZeta
import TurnMean
import Discriminant23RamifiedPrime
import OrbPlaced31
import TurnFront
import OrbSextic
import RelativeLayer
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Calculus.LogDeriv
import Mathlib.Tactic.LinearCombination
import OAI.NumberTheory.ExtendedRiemannHypothesis.Zeta.Trivial

/- Real nonvanishing -/
namespace PrimeOrb.Continuous
open FieldTarget ArtinPrimitiveRootsConjecture
open DedekindZetaZeroFree.AbelianQuotient
open OAI.NumberTheory.ExtendedRiemannHypothesis

local notation "Kquad" => (FieldTarget.discriminant23QuadraticSubfield : Type)

/-- A quadratic zero would force the completed signed base reading to
vanish. Its real part is at most −3/13 on the entire low strip. -/
theorem quadratic_band {g : ℂ → ℂ} (hg : IsContinuation Kquad g)
    {z : ℂ} (hl : 0 < z.re) (hu : z.re < 1) (hi : |z.im| ≤ 7 / 6) :
    g z ≠ 0 := by
  have hone : z ≠ 1 := by rintro rfl; norm_num at hu
  have hG : IsDedekindZeta Kquad (meromorphicZeta g) :=
    ⟨fun _ hs => (hg.analyticAt hs).differentiableAt.differentiableWithinAt,
      fun _ hs => hg.meromorphicZeta_eq hs⟩
  intro hz
  have hzero : mixedThetaContinuation Kquad z = 0 := by
    rw [continuation_eq_off_one (mixedThetaContinuation_isDedekind Kquad) hG hone,
      meromorphicZeta, hz, zero_div]
  have bound := re_discriminant23_signed_base_le_on_wide_strip hl hu hi
  rw [(mixedThetaSignedReading_zero_iff Kquad z hl hu).mpr hzero] at bound
  norm_num at bound

/-- WindowChoice.tex:224–234. The low-strip certificate in fact covers
every real point of the open strip. -/
theorem quadratic_nonzero {g : ℂ → ℂ}
    (hg : OAI.NumberTheory.ExtendedRiemannHypothesis.IsContinuation
      (FieldTarget.discriminant23QuadraticSubfield : Type) g)
    {x : ℝ} (hx : 1/2 < x) (hu : x < 1) : g x ≠ 0 :=
  quadratic_band hg (by simpa using (show 0 < x by linarith)) (by simpa using hu) (by norm_num)

#print axioms quadratic_band
#print axioms quadratic_nonzero

end PrimeOrb.Continuous

/- The ramified prime -/
noncomputable section
namespace PrimeOrb.Ramified31
open FieldTarget NumberField OAI.NumberTheory.Transcendence.Arith
open OAI.NumberTheory.ExtendedRiemannHypothesis.Primes
open scoped NumberField Classical
local notation "W" => Discriminant23GaloisField
local notation "F23" => (discriminant23QuadraticSubfield : Type)
set_option maxHeartbeats 1200000
set_option maxRecDepth 8000

/-- A square principal ideal forces even absolute ramification indices. -/
theorem even_idx {K : Type} [Field K] [NumberField K] (v : FinPlace K)
    (x : 𝓞 K) (hx : x^2 = -(v.resPrime.val : 𝓞 K)) : 2 ∣ v.e := by
  have he : v.e = multiplicity v.asIdeal (Ideal.span {(v.resPrime.val : 𝓞 K)}) := by
    rw [FinPlace.e, Ideal.IsDedekindDomain.ramificationIdx_eq_multiplicity (v.asIdeal.under ℤ),
      v.under_int, Ideal.map_span, Set.image_singleton, map_natCast]
    apply Ideal.map_ne_bot_of_ne_bot
    rw [v.under_int]
    simpa using v.resPrime.property.ne_zero
  have hi : Ideal.span {(v.resPrime.val : 𝓞 K)} = Ideal.span {x} ^ 2 := by
    rw [Ideal.span_singleton_pow,hx,Ideal.span_singleton_neg]
  rw [he,hi,multiplicity_pow (Ideal.prime_of_isPrime v.ne_bot v.isPrime)]
  exact dvd_mul_right _ _

theorem even_23 (v : FinPlace W) (h : v.resPrime.val = 23) : 2 ∣ v.e := by
  apply even_idx v (algebraMap (𝓞 F23) (𝓞 W) discriminant23RamifiedGenerator)
  rw [← map_pow,discriminant23_ramifiedGenerator_sq,map_neg,map_ofNat,h,Nat.cast_ofNat]

theorem empty_23 (g : Gal(W/ℚ)) (p : Nat.Primes) (hp : p.val = 23) :
    frobPlaces g p = ∅ := by
  apply Finset.eq_empty_of_forall_notMem
  intro v hv
  obtain ⟨hv,hg⟩ := mem_frobPlaces.mp hv
  have h := even_23 v (by rw [hv,hp])
  rw [hg.1] at h
  exact (by decide : ¬ (2:ℕ) ∣ 1) h

theorem weight_23 (g : Gal(W/ℚ)) (p : Nat.Primes) (hp : p.val = 23) :
    primeWeight g p = 0 := by
  rw [primeWeight,mass,empty_23 g p hp,Finset.sum_empty,zero_mul]

theorem turn_23 (p : Nat.Primes) (hp : p.val = 23) : TurnMean.turn p = 0 := by
  obtain ⟨x,hx⟩ := Paper.one_turn
  rw [TurnMean.turn,hx,weight_23 _ p hp,mul_zero]

#print axioms even_idx
#print axioms even_23
#print axioms empty_23
#print axioms weight_23
#print axioms turn_23
end PrimeOrb.Ramified31
end

/- Subtraction of the two orders -/
noncomputable section
namespace PrimeOrb.Continuous
open OAI.NumberTheory.ExtendedRiemannHypothesis
def orderMatch (f F : ℂ → ℂ) (β : ℝ) :=
  ∀ z : ℂ, β < z.re → z.re < 1 →
    meromorphicOrderAt f z = 3 * meromorphicOrderAt F z

theorem remove_one {K : Type} [Field K] [NumberField K] {f : ℂ → ℂ}
    (hf : IsContinuation K f) {s : ℂ} (hs : s ≠ 1) :
    meromorphicOrderAt (meromorphicZeta f) s = meromorphicOrderAt f s := by
  have ha : AnalyticAt ℂ (fun z : ℂ => z-1) s := analyticAt_id.sub analyticAt_const
  change meromorphicOrderAt (f / (fun z : ℂ => z-1)) s = _
  rw [meromorphicOrderAt_div (hf.entire.analyticAt _).meromorphicAt ha.meromorphicAt,
    ha.meromorphicNFAt.meromorphicOrderAt_eq_zero_iff.mpr (sub_ne_zero.mpr hs),sub_zero]

end PrimeOrb.Continuous
end
#print axioms PrimeOrb.Continuous.remove_one
/- III. Pole order of the combined series. -/
noncomputable section
namespace PrimeOrb.Continuous
open Filter Complex
open OAI.NumberTheory.ExtendedRiemannHypothesis
open scoped Topology
set_option maxHeartbeats 1600000
set_option maxRecDepth 6200
variable {K23 L23 : Type} [Field K23] [NumberField K23] [Field L23] [NumberField L23]
variable {f g F q : ℂ → ℂ} {β : ℝ}


/-- The meromorphic function of §26. Its order depends only on the punctured germ. -/
def combined (f F : ℂ → ℂ) (s : ℂ) :=
  (1/2:ℂ)*logDeriv (meromorphicZeta f) s - (3/2:ℂ)*logDeriv (meromorphicZeta F) s

def noPole (f F : ℂ → ℂ) (β : ℝ) :=
  ∀ z : ℂ, β < z.re → z.re < 1 → 0 ≤ meromorphicOrderAt (combined f F) z

theorem joint_order {z : ℂ} (hf : IsContinuation L23 f) (hF : IsContinuation K23 F)
    (hz : z ≠ 1) :
    0 ≤ meromorphicOrderAt (combined f F) z ↔
      meromorphicOrderAt f z = 3 * meromorphicOrderAt F z := by
  let u := meromorphicZeta f
  let v := meromorphicZeta F
  have a : AnalyticAt ℂ u z := hf.analyticAt hz
  have b : AnalyticAt ℂ v z := hF.analyticAt hz
  have hu : meromorphicOrderAt u z ≠ ⊤ := hf.order_ne_top z
  have hv : meromorphicOrderAt v z ≠ ⊤ := hF.order_ne_top z
  have nz {g : ℂ → ℂ} (ag : AnalyticAt ℂ g z) (ng : meromorphicOrderAt g z ≠ ⊤) :
      ∀ᶠ y in 𝓝[≠] z, g y ≠ 0 :=
    ag.eventually_eq_zero_or_eventually_ne_zero.resolve_left
      (fun h => ng (meromorphicOrderAt_eq_top_iff.mpr (h.filter_mono nhdsWithin_le_nhds)))
  let Q := u / v^3
  have hm : MeromorphicAt Q z := a.meromorphicAt.div (b.pow 3).meromorphicAt
  have hr : MeromorphicAt (logDeriv Q) z := hm.deriv.div hm
  have eq : combined f F =ᶠ[𝓝[≠] z] ((fun _ => (1/2:ℂ)) * logDeriv Q) := by
    filter_upwards [nz a hu,nz b hv, a.eventually_analyticAt.filter_mono nhdsWithin_le_nhds,
      b.eventually_analyticAt.filter_mono nhdsWithin_le_nhds] with y au bv ay by'
    have eqv : v^3 = (fun s => v s ^ 3) := funext fun x => Pi.pow_apply v 3 x
    rw [Pi.mul_apply]
    unfold Q
    rw [eqv, logDeriv_div (f := u) (g := fun s => v s ^ 3) y au (pow_ne_zero 3 bv)
      ay.differentiableAt (by'.differentiableAt.pow 3), logDeriv_fun_pow by'.differentiableAt]
    simp only [combined, u, v]
    push_cast
    ring
  have ho : meromorphicOrderAt Q z = meromorphicOrderAt f z - 3 * meromorphicOrderAt F z := by
    rw [← remove_one hf hz,← remove_one hF hz]
    unfold Q
    rw [meromorphicOrderAt_div a.meromorphicAt (b.pow 3).meromorphicAt,
      meromorphicOrderAt_pow b.meromorphicAt]
    norm_num [u,v]
  have hn : meromorphicOrderAt Q z ≠ ⊤ := by
    rw [ho,← remove_one hf hz,← remove_one hF hz]
    change meromorphicOrderAt u z - 3 * meromorphicOrderAt v z ≠ ⊤
    lift meromorphicOrderAt u z to ℤ using hu with i
    lift meromorphicOrderAt v z to ℤ using hv with j
    exact (show (↑(i-3*j) : WithTop ℤ) ≠ ⊤ from WithTop.coe_ne_top)
  have iff : meromorphicOrderAt Q z = 0 ↔
      meromorphicOrderAt f z = 3 * meromorphicOrderAt F z := by
    rw [ho,← remove_one hf hz,← remove_one hF hz]
    change meromorphicOrderAt u z - 3 * meromorphicOrderAt v z = 0 ↔
      meromorphicOrderAt u z = 3 * meromorphicOrderAt v z
    lift meromorphicOrderAt u z to ℤ using hu with i
    lift meromorphicOrderAt v z to ℤ using hv with j
    change ((↑(i-3*j) : WithTop ℤ) = ↑(0:ℤ)) ↔ ((i:WithTop ℤ) = ↑(3*j))
    rw [WithTop.coe_inj,WithTop.coe_inj,sub_eq_zero]
  rw [← iff,meromorphicOrderAt_congr eq,meromorphicOrderAt_mul (f := fun _ : ℂ => (1/2:ℂ)) analyticAt_const.meromorphicAt hr,
    meromorphicOrderAt_const,ite_eq_right (by norm_num),zero_add]
  constructor
  · intro h
    by_contra bad
    rw [meromorphicOrderAt_logDeriv_eq_neg_one bad hn] at h
    have impossible : (0:ℤ) ≤ -1 := WithTop.coe_le_coe.mp (show ((0:ℤ):WithTop ℤ) ≤ ↑(-1:ℤ) from h)
    norm_num at impossible
  · exact meromorphicOrderAt_logDeriv_nonneg hm

theorem no_pole_iff (hf : IsContinuation L23 f) (hF : IsContinuation K23 F) :
    noPole f F β ↔ orderMatch f F β := by
  constructor
  · exact fun h z a b => (joint_order hf hF (by rintro rfl; simp at b)).mp (h z a b)
  · exact fun h z a b => (joint_order hf hF (by rintro rfl; simp at b)).mpr (h z a b)

end PrimeOrb.Continuous
end
#print axioms PrimeOrb.Continuous.joint_order
#print axioms PrimeOrb.Continuous.no_pole_iff

/- The arithmetic specialization -/
noncomputable section
namespace PrimeOrb.Sharp31
open FieldTarget Filter Real AggregateReceiver NumberField MeasureTheory Set
open FieldTarget.PrimePairs.RelativeSelector
open OAI.NumberTheory.ExtendedRiemannHypothesis Primes
open PrimeOrb.BoxPole PrimeOrb.Box26 PrimeOrb.Continuous PrimeOrb.Trimming
open scoped Classical
set_option maxHeartbeats 1900000
set_option maxRecDepth 6200
local notation "F23" => (discriminant23QuadraticSubfield : Type)
local notation "L23" => Discriminant23GaloisField
variable {f g : ℂ → ℂ} {c Q J β : ℝ}

def residue (f g : ℂ → ℂ) (s : ℂ) := 6 * AxisLayer.residue Sextic.inc f g s

/-- The prime at 23 has zero turn weight even before any cutoff.
For every other prime the summand is the prescribed three-cycle term. -/
theorem exact_weight (p : Nat.Primes) :
    TurnMean.turn p = if p.val ≠ 23 ∧ Sextic.tag23 p.val = 2 then
      3*((p.val:ℝ)-1)/(p.val:ℝ)^2 * Real.log p.val else 0 := by
  by_cases hr : p.val = 23
  · simp [Ramified31.turn_23 p hr,hr]
  rw [TurnMean.turn,Sextic.average p hr,ClassRows.turn,dLog]
  by_cases h : Sextic.tag23 p.val = 2 <;> simp [hr,h]
  ring

lemma real_sign (hf : IsContinuation L23 f) (hg : IsContinuation F23 g)
    (x : ℝ) (hx : 1/2 < x) (hu : x < 1) :
    ∃ t : ℝ, 0 ≤ t ∧ residue f g x = (t:ℂ) := by
  have h1 : (x:ℂ) ≠ 1 := by exact_mod_cast hu.ne
  have hn : meromorphicZeta g x ≠ 0 := mt (meromorphicZeta_zero_iff h1).mp
    (quadratic_nonzero hg hx hu)
  have h0 : orderPerDegree F23 g x = 0 := by
    simp [orderPerDegree, WithTop.untop₀_eq_zero, hg.order_ne_top,
      (hg.meromorphicNFAt x).meromorphicOrderAt_eq_zero_iff, hn]
  have hpos := order_nonneg hf (show (x:ℂ).re < 1 from hu)
  have eq : orderPerDegree L23 f x = ((orderPerDegree L23 f x).re:ℂ) := by
    rw [orderPerDegree,← Complex.ofReal_intCast,← Complex.ofReal_natCast,← Complex.ofReal_div,
      Complex.ofReal_re]
  refine ⟨6*((orderPerDegree L23 f x).re/2), by positivity, ?_⟩
  rw [residue,AxisLayer.residue,h0,sub_zero,Sextic.count]
  conv_lhs => rw [eq]
  push_cast
  ring

/-- The analytic input is used in the sextic normalization 1/6.
After rescaling the residue at 1 is one. -/
theorem series (hf : IsContinuation L23 f) (hg : IsContinuation F23 g) :
    ∃ P : ℂ → ℂ, Series TurnMean.turn P (residue f g) := by
  have nz : Nonempty (Layer Sextic.inc) := Fintype.card_pos_iff.mp (by
    rw [Sextic.count]; decide)
  have ha := AxisLayer.analytic Sextic.inc hf hg nz
  rw [← Sextic.mean23,discriminant23_galois_field_finrank] at ha
  obtain ⟨P,reg,ts⟩ := ha.hasResidues
  refine ⟨fun z => 6*P z, ⟨⟨?_,?_,?_,real_sign hf hg⟩,?_,?_⟩⟩
  · intro z hz
    have e := (analyticAt_const (v:=(6:ℂ))).mul (reg z hz)
    convert e using 1
    funext u
    simp only [residue,Pi.mul_apply]
    ring
  · rw [residue,ha.boundary 1 (by simp)]
    norm_num
  · intro z hz he
    rw [residue]
    rcases hz.eq_or_lt with e|lt
    · rw [ha.boundary z e.symm,ite_eq_right he,mul_zero]
    · rw [(ts z lt).1,mul_zero]
  · intro p
    rw [TurnMean.turn]
    exact ⟨mul_nonneg (by norm_num) (ha.nonneg p),
      (mul_le_mul_of_nonneg_left (ha.le p) (by norm_num : (0:ℝ) ≤ 6)).trans_eq (by ring)⟩
  · intro z hz
    have h1 : 1 < (1+z).re := by simp; linarith
    have hs := (ts (1+z) h1).2.mul_left (6:ℂ)
    rw [← hs.tsum_eq]
    refine tsum_congr fun p => ?_
    simp [TurnMean.turn,mul_assoc]

theorem regular (hf : IsContinuation L23 f) (hg : IsContinuation F23 g)
    {s : ℂ} (hs : s.re < 1) (zero : residue f g s = 0) :
    0 ≤ meromorphicOrderAt (combined f g) s := by
  have z1 : s ≠ 1 := by rintro rfl; simp at hs
  apply (joint_order hf hg z1).mpr
  have van : AxisLayer.residue Sextic.inc f g s = 0 :=
    (mul_eq_zero.mp zero).resolve_left (by norm_num)
  rw [AxisLayer.residue,Sextic.count,orderPerDegree,orderPerDegree,
    discriminant23QuadraticSubfield_finrank,discriminant23_galois_field_finrank] at van
  have e : (meromorphicOrderAt (meromorphicZeta f) s).untop₀ =
      3 * (meromorphicOrderAt (meromorphicZeta g) s).untop₀ := by
    apply (Int.cast_injective (α := ℂ))
    push_cast at van ⊢
    linear_combination 12 * van
  rw [← remove_one hf z1, ← remove_one hg z1]
  have e' := congrArg (fun n : ℤ => (n : WithTop ℤ)) e
  simpa [WithTop.coe_untop₀_of_ne_top (hf.order_ne_top s),
    WithTop.coe_untop₀_of_ne_top (hg.order_ne_top s)] using e'

/-- Theorem 26.2, first assertion. Quantification over all placements
precedes the selection of a frequency. -/
theorem forced_window (hf : IsContinuation L23 f) (hg : IsContinuation F23 g)
    (hj : 100000 ≤ J) (hc : 0 < c) (hq : 0 < Q) (hr : c^2*J < 2)
    (hm : Upper TurnMean.turn J c Q) :
    noPole f g (Placement.beta J c) := by
  obtain ⟨_,series'⟩ := series hf hg
  exact fun s hl hu => regular hf hg hu (forced series' hj hc hq hr hm s hl hu)

/-- The second assertion for arbitrary positive integral moment. -/
theorem dyadic_window (hf : IsContinuation L23 f) (hg : IsContinuation F23 g)
    (hc : 0 < c) (hb : 1/2 ≤ β) {j : ℕ} (hj : 1 ≤ j) {C k : ℝ}
    (blocks : ∀ᶠ Z : ℝ in atTop,
      IntegrableOn (fun x => (max (E TurnMean.turn c (Real.log x)) 0)^j / x) (Ioc Z (2*Z)) ∧
      (∫ x in Ioc Z (2*Z), (max (E TurnMean.turn c (Real.log x)) 0)^j / x) ≤
        C * Z^(-(j:ℝ)*(1-β)) * (Real.log Z)^k) :
    noPole f g β := by
  obtain ⟨_,series'⟩ := series hf hg
  exact fun s hl hu => regular hf hg hu (series'.dyadic hc hb hj blocks s hl hu)

/-- Corollary 26.4, implication (i) to (iii), including equality at the
left edge. This argument requires no trigonometric expansion. -/
theorem closed_edge (hf : IsContinuation L23 f) (hg : IsContinuation F23 g)
    (hj : 100000 ≤ J) (hc : 0 < c) (hq : 0 < Q) (hr : c^2*J < 2)
    (hm : Little TurnMean.turn J c Q) :
    ∀ s : ℂ, Placement.beta J c ≤ s.re → s.re < 1 →
      0 ≤ meromorphicOrderAt (combined f g) s := by
  obtain ⟨_,series'⟩ := series hf hg
  exact fun s hl hu => regular hf hg hu (edge series' hj hc hq hr hm s hl hu)

/-- Corollary 26.5, implication (i) to (ii). The bound may depend on c. -/
theorem fixed_J (hf : IsContinuation L23 f) (hg : IsContinuation F23 g)
    (hj : 100000 ≤ J) (hq : 0 < Q)
    (hm : ∀ c : ℝ, 0 < c → c^2*J < 2 → Upper TurnMean.turn J c Q) :
    noPole f g (1/2+50/(2*J+98)) := by
  obtain ⟨_,series'⟩ := series hf hg
  exact fun s hl hu => regular hf hg hu (all_widths series' hj hq hm s hl hu)
end PrimeOrb.Sharp31
end

#print axioms PrimeOrb.Sharp31.exact_weight
#print axioms PrimeOrb.Sharp31.real_sign
#print axioms PrimeOrb.Sharp31.series
#print axioms PrimeOrb.Sharp31.regular
#print axioms PrimeOrb.Sharp31.forced_window
#print axioms PrimeOrb.Sharp31.dyadic_window
#print axioms PrimeOrb.Sharp31.closed_edge
#print axioms PrimeOrb.Sharp31.fixed_J
