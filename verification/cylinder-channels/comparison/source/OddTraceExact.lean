import OddTraceCertificate
import OddTrace180

/-!
# A 120-place bracket from the determinant alone

Both comparisons clear all denominators. The computation of the
scaled moment is separate from the two endpoint comparisons.
-/
namespace SuperZeta.Moments
open UnitSpectrum

private def a : ℕ :=
  739085133215160641655312087673873404013411758900757464965680635773284654883547594599376106931766531849801246643969314326

private def c : ℕ :=
  739085133215160641655312087673873404013411758900757464965680635773284654883547594599376106931766531849801246644005011730

private def b : ℕ := 10^120

private theorem left_integer :
    (a:ℤ)^(2*180) * (scaled180 * 9^180 + budget 180) < (b:ℤ)^(2*180) * denom 180 := by
  decide +kernel

private theorem right_integer :
    (b:ℤ)^(2*180) * denom 180 < (c:ℤ)^(2*180) * (scaled180 * 9^180 - budget 180) := by
  decide +kernel

theorem trace_interval_120 :
    (739085133215160641655312087673873404013411758900757464965680635773284654883547594599376106931766531849801246643969314326:ℝ) / 10^120
      < dottie ∧ dottie <
    (739085133215160641655312087673873404013411758900757464965680635773284654883547594599376106931766531849801246644005011730:ℝ) / 10^120 := by
  have h := certified_trace (m:=180) (a:=a) (b:=b) (c:=c) (by decide) (by decide)
    (by rw [entry_180]; exact left_integer) (by rw [entry_180]; exact right_integer)
  simpa only [a,b,c,Nat.cast_pow,Nat.cast_ofNat] using h

end SuperZeta.Moments
#print axioms SuperZeta.Moments.trace_interval_120
