import AxisMean
import AxisRoute
import OrbitAny
import OrbitTogether

/-!
# A layer mean forces an excess in a single channel

The same physical record can carry arbitrarily many labels. At each
digit base we choose a channel after taking the mean. On a cofinal
subsequence the channel can be fixed, even without analytic continuation
of the individual channels. This uses the project's simultaneous
rounding theorem for every exponent.
-/
namespace FieldTarget.AxisSignal
open Filter NumberField
open OAI.NumberTheory.ExtendedRiemannHypothesis.Primes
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
      ∃ g : G, ∃ᶠ s in Scale.large q P, s.Excess (j g)⁻¹ := by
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
  apply frequently_exists.mp
  rw [Scale.large,frequently_comap,frequently_atTop]
  intro n
  obtain ⟨b,⟨hbn,u,_,he⟩,hb,hs,hround⟩ := ((OrbitCap.cofinal_powers hq (by omega : 0 < J)).and_eventually
    ((eventually_ge_atTop n).and ((h q hq).and (OrbitAny.rounded q J hq)))).exists
  obtain ⟨g,H,hH,hsm⟩ := hs
  obtain ⟨L,core,hL,hex⟩ := hround H _ _ hH.subset
    (primeWeight_nonneg _) (primeWeight_le _) hsm
  let s : Scale q P := ⟨b,b^J,u,hbn,rfl,he,L,core,H,hL,hH⟩
  refine ⟨b,hb,s,rfl,g,?_⟩
  rw [Scale.Excess,inv_inv]
  exact hex

theorem signal : PrimePairs.AxisRoute.Signal := by
  intro K _ _ G _ _ j r hr hs z hl hu hit
  obtain ⟨_,P,_,_,_,h⟩ := simultaneous (fun _ => 0) 0 j hr hs hl hu hit
  exact ⟨P, fun q hq => frequently_exists.mpr (h q hq)⟩

end FieldTarget.AxisSignal

#print axioms FieldTarget.AxisSignal.simultaneous
#print axioms FieldTarget.AxisSignal.signal
