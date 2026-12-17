import OddTraceExact
import OddDottieCheck

/-!
# Two proofs of the same first 110 decimal places

The floor states the exact digit claim, without rounding. The
interval-to-floor step is shared. The two interval proofs use
different arguments.
-/
namespace SuperZeta.Moments
open UnitSpectrum

set_option maxRecDepth 4096 in
private theorem digits {y : ℝ}
    (h : (739085133215160641655312087673873404013411758900757464965680635773284654883547594599376106931766531849801246643969314326:ℝ) / 10^120
        < y ∧ y <
      (739085133215160641655312087673873404013411758900757464965680635773284654883547594599376106931766531849801246644005011730:ℝ) / 10^120) :
    ⌊10^110*y⌋₊ = 73908513321516064165531208767387340401341175890075746496568063577328465488354759459937610693176653184980124664 := by
  rw [Nat.floor_eq_iff' (by decide)]
  constructor
  · apply le_trans _ (mul_le_mul_of_nonneg_left h.1.le (by positivity : (0:ℝ) ≤ 10^110))
    norm_num
  · apply lt_of_lt_of_le (mul_lt_mul_of_pos_left h.2 (by positivity : (0:ℝ) < 10^110))
    norm_num

theorem digits_from_trace :
    ⌊10^110*dottie⌋₊ = 73908513321516064165531208767387340401341175890075746496568063577328465488354759459937610693176653184980124664 :=
  digits trace_interval_120

theorem digits_from_cosine :
    ⌊10^110*dottie⌋₊ = 73908513321516064165531208767387340401341175890075746496568063577328465488354759459937610693176653184980124664 :=
  digits dottie_interval_120

end SuperZeta.Moments
#print axioms SuperZeta.Moments.digits_from_trace
#print axioms SuperZeta.Moments.digits_from_cosine
