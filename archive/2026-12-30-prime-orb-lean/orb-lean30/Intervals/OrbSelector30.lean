import DedekindDiscriminant23DottieReading
import OAI.NumberTheory.ExtendedRiemannHypothesis.DedekindZeta
import TurnFront
import AxisMean
import OrbitAny
import OrbitRescale

/- Quadratic strip, from Quadratic/Quadratic30.lean -/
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

/- Cofinal order criterion -/
/-!
The necessity of order cancellation from the original inequalities on
an unbounded set of fixed exponents. The selected-interval lemma
cofinal_obstruction is the proof of PrimeOrb.Single.dense in OrbSingle.lean.
It uses the earlier boundary, which suffices in this cofinal argument.
This file does not use a fixed-J optimal boundary.
-/
noncomputable section
namespace PrimeOrb.Continuous
open Filter Real FieldTarget AggregateReceiver NumberField
open FieldTarget.PrimePairs.RelativeSelector
open OAI.NumberTheory.ExtendedRiemannHypothesis Primes
open scoped Classical
set_option maxHeartbeats 1600000
set_option maxRecDepth 6200
local notation "F23" => (discriminant23QuadraticSubfield : Type)
local notation "L23" => Discriminant23GaloisField
variable {d : ℕ} {w : Nat.Primes → ℝ} {r : ℂ → ℂ} {z : ℂ}

theorem cofinal_obstruction (h : PrimeAnalytic w r d)
    (sign : ∀ x : ℝ, 1/2 < x → x < 1 → 0 ≤ (r x).re)
    {J : ℕ} (hj : 100000 ≤ J)
    (hit : 1/2 + 51 / (2*(J:ℝ)+100) < z.re) (hu : z.re < 1) (hne : r z ≠ 0) :
    ∃ P : ScaleParams, P.J = J ∧ ∀ q : ℕ, 1 < q →
      ∀ᶠ k : ℕ in atTop, ∃ s : Scale q P, s.b = q^k ∧
        BandExcess s.b s.m q s.H s.core d w := by
  obtain ⟨c,hc,late⟩ := AxisMean.select (w := fun _ : Unit => w)
    (fun _ => h.nonneg) (fun _ => h.le) (r := r) (d := d) (by simpa using h) sign
    (by omega : 0 < J) hit hu hne
  let P : ScaleParams := ⟨J,hj,c,hc⟩
  refine ⟨P,rfl,fun q hq => ?_⟩
  have ht := tendsto_pow_atTop_atTop_of_one_lt hq
  filter_upwards [ht.eventually (eventually_ge_atTop 2),ht.eventually (late q hq),
    ht.eventually (OrbitAny.rounded q J hq)] with k hb hs hround
  obtain ⟨_,H,hH,hsm⟩ := hs
  obtain ⟨L,core,hL,hex⟩ := hround H _ _ hH.subset h.nonneg h.le hsm
  exact ⟨⟨q^k,(q^k)^J,k*J,hb,rfl,(pow_mul ..).symm,L,core,H,hL,hH⟩,rfl,hex⟩

/-- The threshold in the hypothesis depends on the selected J, q and c.
One may even choose q after c in this formulation. -/
def cofinalTests : Prop :=
  ∀ N : ℕ, ∃ J : ℕ, N ≤ J ∧ 100000 ≤ J ∧
    ∀ P : ScaleParams, P.J = J → ∃ q : ℕ, 1 < q ∧
      ∀ᶠ s in Scale.large q P, ¬ BandExcess s.b s.m q s.H s.core 6 (derivedAverage L23)

theorem cofinal_of_receiver (ha : AggregateNoExcess L23) : cofinalTests := by
  unfold AggregateNoExcess at ha
  rw [discriminant23_galois_field_finrank] at ha
  obtain ⟨q,hq,late⟩ := ha
  intro N
  exact ⟨max N 100000, le_max_left _ _, le_max_right _ _, fun P _ => ⟨q,hq,late P⟩⟩

theorem cofinal_zero {r : ℂ → ℂ}
    (h : PrimeAnalytic (derivedAverage L23) r 6)
    (sign : ∀ x : ℝ, 1/2 < x → x < 1 → 0 ≤ (r x).re)
    (test : cofinalTests)
    (hl : 1/2 < z.re) (hu : z.re < 1) : r z = 0 := by
  by_contra hn
  have gap : 0 < z.re - 1/2 := sub_pos.mpr hl
  obtain ⟨N,hN⟩ := exists_nat_gt (51/(z.re-1/2))
  obtain ⟨J,hJ,hj,good⟩ := test N
  have hj' : (N:ℝ) ≤ J := by exact_mod_cast hJ
  have hit : 1/2 + 51/(2*(J:ℝ)+100) < z.re := by
    rw [add_comm,← lt_sub_iff_add_lt,div_lt_iff₀ (by positivity),mul_comm,
      ← div_lt_iff₀ gap]
    linarith [Nat.cast_nonneg (α := ℝ) J]
  obtain ⟨P,e,bad⟩ := cofinal_obstruction h sign hj hit hu hn
  obtain ⟨q,hq,ok⟩ := good P e
  rw [Scale.large,eventually_comap] at ok
  have late := (tendsto_pow_atTop_atTop_of_one_lt hq).eventually ok
  obtain ⟨k,hk,s,sk,contra⟩ := (late.and (bad q hq)).exists
  exact hk s sk contra

/-- The pole at one is excluded. -/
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

theorem match_of_cofinal {f F : ℂ → ℂ} (hf : IsContinuation L23 f)
    (hF : IsContinuation F23 F)
    (tests : cofinalTests) : orderMatch f F (1/2) := by
  have nz : Nonempty (Layer Sextic.inc) := Fintype.card_pos_iff.mp (by
    rw [Sextic.count]; decide)
  have an := AxisLayer.analytic Sextic.inc hf hF nz
  rw [← Sextic.mean23,discriminant23_galois_field_finrank] at an
  have sign (x : ℝ) (hx : 1/2 < x) (hu : x < 1) :
      0 ≤ (AxisLayer.residue Sextic.inc f F x).re := by
    have h1 : (x:ℂ) ≠ 1 := by exact_mod_cast hu.ne
    have hn : meromorphicZeta F x ≠ 0 := mt (meromorphicZeta_zero_iff h1).mp
      (quadratic_nonzero hF hx hu)
    have h0 : orderPerDegree F23 F x = 0 := by
      simp [orderPerDegree, WithTop.untop₀_eq_zero, hF.order_ne_top,
        (hF.meromorphicNFAt x).meromorphicOrderAt_eq_zero_iff, hn]
    rw [AxisLayer.residue,h0,sub_zero,Sextic.count]
    norm_num
    exact div_nonneg (order_nonneg hf (show (x:ℂ).re < 1 from hu)) (by norm_num)
  intro z hl hu
  have z1 : z ≠ 1 := by rintro rfl; simp at hu
  have zero := cofinal_zero an sign tests hl hu
  rw [AxisLayer.residue,Sextic.count,orderPerDegree,orderPerDegree,
    discriminant23QuadraticSubfield_finrank,discriminant23_galois_field_finrank] at zero
  have e : (meromorphicOrderAt (meromorphicZeta f) z).untop₀ =
      3 * (meromorphicOrderAt (meromorphicZeta F) z).untop₀ := by
    apply (Int.cast_injective (α := ℂ))
    push_cast at zero ⊢
    linear_combination 12 * zero
  rw [← remove_one hf z1, ← remove_one hF z1]
  have e' := congrArg (fun n : ℤ => (n : WithTop ℤ)) e
  simpa [WithTop.coe_untop₀_of_ne_top (hf.order_ne_top z),
    WithTop.coe_untop₀_of_ne_top (hF.order_ne_top z)] using e'

end PrimeOrb.Continuous
#print axioms PrimeOrb.Continuous.cofinal_obstruction
#print axioms PrimeOrb.Continuous.cofinal_of_receiver
#print axioms PrimeOrb.Continuous.cofinal_zero
#print axioms PrimeOrb.Continuous.remove_one
#print axioms PrimeOrb.Continuous.match_of_cofinal

end
