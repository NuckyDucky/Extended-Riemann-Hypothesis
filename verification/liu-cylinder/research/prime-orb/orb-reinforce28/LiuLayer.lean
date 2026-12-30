import AxisSparse
import NonCMFieldDescent
import FormalTargets.ExtendedRiemannHypothesis

/-!
One nonnegative prime weight per extension. We retain the arithmetic mean until
the last inequality. Compare Liu, long paper (34) and §12, with AxisMean.select.
This is a conditional reduction. The hypotheses below concern our own scales.
Uses the analytic and scale API of OpenAI math, Apache-2.0, revision
0a7d702ba75db81ba09de7600adeefcd637588c1, and the project's AxisSparse.
-/
namespace FieldTarget.LiuLayer

open PrimePairs PrimePairs.AxisSparse PrimePairs.RelativeSelector
open Filter NumberField ArtinPrimitiveRootsConjecture MinimalCompositum PrimeHorn
open OAI.NumberTheory.ExtendedRiemannHypothesis
open OAI.NumberTheory.ExtendedRiemannHypothesis.Primes
open scoped Classical

/-- Unbounded exponents. Fix the regularity constant before selecting q.
There need only be unboundedly many good bases. -/
def SmoothCap (w : Nat.Primes → ℝ) (d : ℕ) : Prop :=
  ∃ᶠ J : ℕ in atTop, ∀ c : ℝ, 0 < c → ∃ q : ℕ, 1 < q ∧
    ∃ᶠ b : ℕ in atTop, ¬ ∃ H, RegularH b (b^J) c H ∧ Smoothed b (b^J) q H d w

/-- The rounded version has only one scalar weight. -/
def BandCap (w : Nat.Primes → ℝ) (d : ℕ) : Prop :=
  ∃ᶠ J : ℕ in atTop, ∀ hJ : 100000 ≤ J, ∀ c : ℝ, ∀ hc : 0 < c,
    ∃ q : ℕ, 1 < q ∧ Along q ⟨J,hJ,c,hc⟩
      (fun s => ¬ BandExcess s.b s.m q s.H s.core d w)

variable {w : Nat.Primes → ℝ} {r : ℂ → ℂ} {d : ℕ}

theorem smooth_of_band (ha : PrimeAnalytic w r d) (cap : BandCap w d) :
    SmoothCap w d := by
  apply (Filter.Frequently.and_eventually cap (eventually_ge_atTop 100000)).mono
  rintro J ⟨hj,hJ⟩ c hc
  let P : ScaleParams := ⟨J,hJ,c,hc⟩
  obtain ⟨q,hq,hs⟩ := hj hJ c hc
  refine ⟨q,hq,?_⟩
  have ht := tendsto_pow_atTop_atTop_of_one_lt hq
  intro hbad
  obtain ⟨k,no,hb,hround,H,hH,hsm⟩ :=
    (Filter.Frequently.and_eventually hs (ht.eventually
      ((eventually_ge_atTop 2).and ((OrbitAny.rounded q J hq).and
        (show ∀ᶠ b : ℕ in atTop, ∃ H, RegularH b (b^J) c H ∧ Smoothed b (b^J) q H d w by
          simpa only [not_not] using hbad))))).exists
  obtain ⟨L,core,hL,hex⟩ := hround H _ _ hH.subset ha.nonneg ha.le hsm
  let s : Scale q P := ⟨q^k,(q^k)^J,k*J,hb,rfl,(pow_mul ..).symm,L,core,H,hL,hH⟩
  exact no s rfl hex

/-- Treat the already averaged weight as a singleton family. -/
theorem vanish (ha : PrimeAnalytic w r d)
    (sign : ∀ x : ℝ, 1/2 < x → x < 1 → 0 ≤ (r x).re)
    (cap : SmoothCap w d) {z : ℂ} (hl : 1/2 < z.re) (hu : z.re < 1) :
    r z = 0 := by
  by_contra hit
  obtain ⟨N,hN⟩ := exists_nat_gt ((51/(z.re-1/2)-100)/2)
  obtain ⟨J,hJ,hbig⟩ := (Filter.Frequently.and_eventually cap
    (eventually_ge_atTop (N+1))).exists
  have cut := (OrbitSpread.cutoff hl J).mpr (hN.trans_le
    (Nat.cast_le.mpr (show N ≤ J by omega)))
  obtain ⟨c,hc,force⟩ := AxisMean.select (w := fun _ : Unit => w) (r := r) (d := d)
    (fun _ => ha.nonneg) (fun _ => ha.le) (by simpa using ha) sign
    (by omega : 0 < J) cut hu hit
  obtain ⟨q,hq,avoid⟩ := hJ c hc
  obtain ⟨b,hno,_,H,hH,hs⟩ := (avoid.and_eventually (force q hq)).exists
  exact hno ⟨H,hH,hs⟩

def RationalCap : Prop :=
  SmoothCap (primeWeight (1 : Gal(ℚ/ℚ))) (Module.finrank ℚ ℚ)

theorem rational (cap : RationalCap) : DedekindZetaRH ℚ := by
  apply RelativeERH.from_right
  intro f hf z hl hu hz
  have sign (x : ℝ) (hx : 1/2 < x) (hy : x < 1) :
      0 ≤ (-orderPerDegree ℚ f x).re := by
    have hn : (x : ℂ) ≠ 1 := by exact_mod_cast hy.ne
    have h : meromorphicZeta f x ≠ 0 := by
      rw [hf.meromorphicZeta_eq_riemannZeta hn]
      exact CylinderDyadic.real_nonzero (by linarith : 0 < x) hy
    have he : orderPerDegree ℚ f x = 0 := by
      simp [orderPerDegree,WithTop.untop₀_eq_zero,hf.order_ne_top,
        (hf.meromorphicNFAt _).meromorphicOrderAt_eq_zero_iff,h]
    simp [he]
  exact neg_ne_zero.mpr (order_detects hf hz)
    (vanish (OrbitAnalyticTurn.identity hf) sign cap hl hu)

variable {k K : Type} [Field k] [NumberField k] [Field K] [NumberField K] [IsGalois ℚ K]

/-- No test is requested on an empty relative layer. -/
def LayerCap (i : k →+* K) : Prop :=
  ∀ [Fintype (Layer i)] [Nonempty (Layer i)], SmoothCap (AxisLayer.mean i) (Module.finrank ℚ K)

theorem lift (i : k →+* K) (hk : DedekindZetaRH k) (cap : LayerCap i) :
    DedekindZetaRH K := by
  apply RelativeERH.from_right
  intro f hf z hl hu hz
  obtain ⟨F,hF,_⟩ := existsContinuation k
  have diff : orderPerDegree K f z - orderPerDegree k F z ≠ 0 := by
    rw [base_order_zero hF hk hl hu,sub_zero]
    exact order_detects hf hz
  let hne := AxisLayer.nonempty i hf hF hl diff
  let := Fintype.ofFinite (Layer i)
  have sign (x : ℝ) (hx : 1/2 < x) (hy : x < 1) :
      0 ≤ (AxisLayer.residue i f F x).re := by
    rw [AxisLayer.residue,base_order_zero hF hk hx hy,sub_zero,
      ← Complex.ofReal_natCast,Complex.div_ofReal_re]
    exact div_nonneg (order_nonneg hf hy) (Nat.cast_nonneg _)
  have he := vanish (AxisLayer.analytic i hf hF hne) sign cap hl hu
  exact div_ne_zero diff (by exact_mod_cast Fintype.card_pos.ne' :
    (Fintype.card (Layer i) : ℂ) ≠ 0) he

/-- Direct descent only asks for the layers over the rational field. -/
def OverQ : Prop :=
  ∀ (L : Type) [Field L] [NumberField L] [IsGalois ℚ L], LayerCap (algebraMap ℚ L)

theorem strip (hq : RationalCap) (cap : OverQ) (F : Type) [Field F] [NumberField F] :
    DedekindZetaRH F := by
  apply allRH_of_twelfth_root_sextic_overfield_RH _ F
  intro L _ _ _ _ _
  exact lift (algebraMap ℚ L) (rational hq) (cap L)

theorem conclusion (hq : RationalCap) (cap : OverQ) :
    _root_.ExtendedRiemannHypothesis.Statement := by
  intro F _ _
  obtain ⟨f,hf,_⟩ := existsContinuation F
  refine ⟨f,hf.entire,hf.eqOn,fun z hp hz => ?_⟩
  rcases lt_or_ge z.re 1 with hu|hu
  · have hne : z ≠ 1 := by rintro rfl; simp at hu
    exact strip hq cap F _ (continuation_dedekind hf) z hp hu
      ((meromorphicZeta_zero_iff hne).mpr hz)
  · exact (AxisLayer.right hf hu hz).elim

end FieldTarget.LiuLayer

#print axioms FieldTarget.LiuLayer.smooth_of_band
#print axioms FieldTarget.LiuLayer.vanish
#print axioms FieldTarget.LiuLayer.rational
#print axioms FieldTarget.LiuLayer.lift
#print axioms FieldTarget.LiuLayer.conclusion
