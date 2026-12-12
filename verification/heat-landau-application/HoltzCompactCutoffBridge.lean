import New.Endgame.PrimeError
import HoltzCutoffScale

namespace ERH.ExternalResearch.Holtz

noncomputable section

/-- The auxiliary-cutoff excess formed from the compact library's exact
prime-power remainder, including its original centering. -/
def compactAuxiliaryExcess (d M : ℕ) [Fact d.Prime] [NeZero M]
    (x X c : ℝ) : ℝ :=
  primeError d M x - primeError d M X + c * primeError d 1 X

theorem compactAuxiliaryExcess_error (d M : ℕ) [Fact d.Prime] [NeZero M]
    (x X c EQ E1 : ℝ) (hc : 0 ≤ c)
    (hQ : |primeError d M X| ≤ EQ) (h1 : |primeError d 1 X| ≤ E1) :
    |compactAuxiliaryExcess d M x X c - primeError d M x| ≤ EQ + c * E1 :=
  two_cutoff_error_bound _ _ _ _ _ _ hc hQ h1

/-- Conditional sampled error transfer with the actual compact remainder;
the large-X arithmetic bounds remain explicit. -/
theorem compactAuxiliaryExcess_fourth_power (d M : ℕ) [Fact d.Prime] [NeZero M]
    (j X c EQ E1 C : ℝ) (hj : 0 < j) (hc : 0 ≤ c)
    (hQ : |primeError d M X| ≤ EQ) (h1 : |primeError d 1 X| ≤ E1)
    (hbudget : EQ + c * E1 ≤ C / (j ^ 4)^2) :
    4 * j ^ 3 *
      |compactAuxiliaryExcess d M (j ^ 4) X c - primeError d M (j ^ 4)| ≤
      4 * C / j ^ 5 :=
  fourth_power_weighted_error j C _ _ hj
    ((compactAuxiliaryExcess_error d M (j ^ 4) X c EQ E1 hc hQ h1).trans hbudget)

end
end ERH.ExternalResearch.Holtz

#print axioms ERH.ExternalResearch.Holtz.compactAuxiliaryExcess_error
#print axioms ERH.ExternalResearch.Holtz.compactAuxiliaryExcess_fourth_power
