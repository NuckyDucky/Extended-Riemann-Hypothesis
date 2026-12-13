import OrbitUniversal
import OrbitStrict
import OrbitGuard

/-!
# Simultaneous estimates over every physical exponent

At a fixed Galois number field a single digit prime works before any
multiplier or exponent is chosen. The bases for the active examples
are t = q^n. This module also characterizes exactly when a nonempty
regular dilation band is available on those powers.
-/
namespace FieldTarget.OrbitAllPowers
open Filter Real Topology NumberField
open OrbitRescale (exponent)
open OrbitUniversal (Tests)
open OAI.NumberTheory.ExtendedRiemannHypothesis.Primes

variable (K : Type) [Field K] [NumberField K] [IsGalois ℚ K]

/-- The same cutoff works for all J and all the calibrated digit tests. -/
theorem simultaneous :
    ∃ q : ℕ, q.Prime ∧ ∃ f : ℕ → ℝ, (∀ b, 0 < f b) ∧ Tendsto f atTop (𝓝 0) ∧
      ∀ᶠ b : ℕ in atTop, ∀ c : ℝ, f b ≤ c →
        Tests q (Module.finrank ℚ K) (fun g : Gal(K/ℚ) => primeWeight g) b c := by
  obtain ⟨q,hq,h⟩ := OrbitGuard.raw K
  exact ⟨q,hq,OrbitUniversal.all hq.two_le (fun J hJ c hc => h ⟨J,hJ,c,hc⟩)⟩

theorem all_exponents :
    ∃ q : ℕ, q.Prime ∧ ∀ c : ℝ, 0 < c → ∀ᶠ b : ℕ in atTop,
      Tests q (Module.finrank ℚ K) (fun g : Gal(K/ℚ) => primeWeight g) b c := by
  obtain ⟨q,hq,f,_,ht,h⟩ := simultaneous K
  refine ⟨q,hq,fun c hc => ?_⟩
  filter_upwards [ht.eventually (gt_mem_nhds hc),h] with b hb hu
  exact hu c hb.le

/-- A nonempty test shared by all the Frobenius readings. The point
where the bound wins may depend on the reading. -/
def Active (q A J : ℕ) (c : ℝ) : Prop :=
  ∀ᶠ n : ℕ in atTop, let t := q^n
    ∃ L C H, RegularL t (t^exponent A J) q L C ∧
      RegularH t (t^exponent A J) c H ∧ H.carrier.Nonempty ∧
      ∀ g : Gal(K/ℚ), ∃ s ∈ H.carrier,
        C.weight (s / Xval (t^A) ((t^A)^J)) (primeWeight g) <
          log q / Module.finrank ℚ K + (t:ℝ)/(t^exponent A J:ℕ)

theorem sharp :
    ∃ q : ℕ, q.Prime ∧ ∀ A J : ℕ, 2 ≤ A → ∀ c : ℝ, 0 < c →
      (Active K q A J c ↔ c < 1 ∧ c^2 * (exponent A J:ℝ) < 2) := by
  obtain ⟨q,hq,h⟩ := all_exponents K
  have hp := tendsto_pow_atTop_atTop_of_one_lt hq.one_lt
  refine ⟨q,hq,fun A J ha c hc => ⟨?_,?_⟩⟩
  · intro act
    obtain ⟨n,⟨_,_,H,_,hH,_⟩,hb⟩ := (act.and (hp.eventually (eventually_ge_atTop 2))).exists
    exact OrbitStrict.strict hb (OrbitRescale.pos ha) hc hH
  · intro ok
    have he := OrbitRescale.pos (J := J) ha
    have hH := (OrbitStrict.eventual_iff he hc).mpr ok
    obtain ⟨_,_,hL⟩ := OrbitRegular.regular hq.two_le he
    filter_upwards [hp.eventually hH,hp.eventually hL,hp.eventually (h c hc),
      hp.eventually (eventually_ge_atTop 2)] with n hr hl hb ht
    obtain ⟨H,hreg⟩ := hr
    obtain ⟨L,C,_,reg,_⟩ := hl
    refine ⟨L,C,H,reg,hreg,OrbitRegular.carrier ht he hc hreg,fun g => ?_⟩
    have hneg := ((hb.raw (exponent A J)).mpr he) (n*exponent A J) (pow_mul _ _ _).symm
      L C H reg hreg g
    rw [BandExcess,OrbitRescale.scale ha J] at hneg
    push Not at hneg
    exact hneg

/-- Explicit regularity constants with one inhabited test at each label. -/
theorem realized :
    ∃ q : ℕ, q.Prime ∧ ∀ A J : ℕ, 2 ≤ A →
      Active K q A J (1/((exponent A J:ℝ)+1)) := by
  obtain ⟨q,hq,h⟩ := sharp K
  refine ⟨q,hq,fun A J ha => (h A J ha _ (by positivity)).mpr ?_⟩
  have he : (0:ℝ) < exponent A J :=
    by exact_mod_cast (OrbitRescale.pos (J := J) ha : 0 < exponent A J)
  constructor
  · exact (div_lt_iff₀ (by positivity)).mpr (by linarith)
  · rw [div_pow,one_pow,one_div_mul_eq_div]
    exact (div_lt_iff₀ (by positivity)).mpr (by nlinarith)

theorem no_pole {G : Type} [Fintype G] (j : G → Gal(K/ℚ)) {r : G → ℂ → ℂ}
    (hr : ∀ g, PrimeAnalytic (primeWeight (j g)) (r g) (Module.finrank ℚ K))
    (hreal : ∀ x : ℝ, 1/2 < x → x < 1 → 0 ≤ (∑ g, r g x).re)
    {ρ : ℂ} (hl : 1/2 < ρ.re) (hu : ρ.re < 1) : ∀ g, r g ρ = 0 := by
  intro i
  by_contra hi
  obtain ⟨q,hq,h⟩ := all_exponents K
  obtain ⟨g,hs⟩ := OrbitJoint.all_labels id (W := fun g => primeWeight (j g))
    hr hreal hl hu ⟨i,hi⟩
  obtain ⟨N,A,ha,_,k,hk,hw⟩ := hs.exists
  exact OrbitUniversal.excludes (E := exponent A A) hq.two_le (OrbitRescale.pos (by omega : 2 ≤ A))
    (h k hk) (j g) (hw q hq.one_lt)

end FieldTarget.OrbitAllPowers

#print axioms FieldTarget.OrbitAllPowers.simultaneous
#print axioms FieldTarget.OrbitAllPowers.all_exponents
#print axioms FieldTarget.OrbitAllPowers.sharp
#print axioms FieldTarget.OrbitAllPowers.realized
#print axioms FieldTarget.OrbitAllPowers.no_pole
