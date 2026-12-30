import GreenFieldPulse
import SignedPrimePairCount
import GaussianSharpMangoldt
import Mathlib.NumberTheory.Chebyshev

/-! The external input is precisely the prime ideal theorem with RH error
for the *same* field, at integer cutoffs. All work after that is local. -/
noncomputable section
namespace RouteA
open FieldTarget FieldTarget.PrimePairs ArtinPrimitiveRootsConjecture
open DyadicPrimeWindow Finset GreenFieldPulse GreenFieldEnergy Real Filter
open scoped ArithmeticFunction.vonMangoldt Classical Asymptotics
open private clippedLogEndpoint from DyadicCellArea
open private FieldTarget.cellIndices_card from DedekindCenteredPrimeArea
variable (L : Type) [Field L] [NumberField L]

def psiL (m : ℕ) : ℝ := ∑ n ∈ Ioc 0 m, numberFieldMangoldt L n

def primeEstimate : Prop := ∃ C ≥ (0:ℝ), ∃ M : ℕ, ∀ m ≥ M,
  |psiL L m - m| ≤ C * √(m:ℝ) * (log m)^2

def late : Prop := ∀ κ δ : ℝ, 0 < κ → 0 < δ → ∀ᶠ u : ℝ in atTop,
  pairs L u ((1+δ)*u) ≤ limit L u ((1+δ)*u) (exp (κ*u))

theorem higher :
    ∃ A ≥ (0:ℝ), ∀ m : ℕ,
      (∑ n ∈ (cellIndices m).filter (fun n => ¬ n.Prime), numberFieldMangoldt L n)
        ≤ A * √(m:ℝ) := by
  obtain ⟨a,ha⟩ := Chebyshev.psi_sub_theta_le_mul_sqrt
  let d := (Module.finrank ℚ L : ℝ)
  have hd : 0 ≤ d := Nat.cast_nonneg _
  refine ⟨d*|a|, by positivity, fun m => ?_⟩
  have h := ha (m:ℝ)
  rw [Chebyshev.psi_sub_theta_eq_sum_not_prime,Nat.floor_natCast] at h
  have sub : cellIndices m ⊆ Ioc 0 m := by
    intro n hn
    simp only [cellIndices,mem_filter,mem_range,mem_Ioc] at hn ⊢
    omega
  calc
    _ ≤ ∑ n ∈ (Ioc 0 m).filter (fun n => ¬n.Prime), numberFieldMangoldt L n :=
      sum_le_sum_of_subset_of_nonneg (filter_subset_filter _ sub)
        (fun n _ _ => (numberFieldMangoldt_rational_majorant L n).1)
    _ ≤ ∑ n ∈ (Ioc 0 m).filter (fun n => ¬n.Prime), d * Λ n :=
      sum_le_sum fun n _ => (numberFieldMangoldt_rational_majorant L n).2
    _ ≤ _ := by
      rw [← mul_sum, mul_assoc]
      exact mul_le_mul_of_nonneg_left (h.trans (mul_le_mul_of_nonneg_right
        (le_abs_self _) (sqrt_nonneg _))) hd

theorem decompose [IsGalois ℚ L] {m : ℕ} (hm : 2*(NumberField.discr L).natAbs ≤ m) :
    centeredSplitPrimeCellScore L m =
      (psiL L (m/2) - ((m/2 : ℕ):ℝ)) - (psiL L m - m) +
      ∑ n ∈ (cellIndices m).filter (fun n => ¬n.Prime), numberFieldMangoldt L n := by
  have he : cellIndices m = Ioc 0 m \ Ioc 0 (m/2) := by
    refine Finset.ext fun n => ?_
    rw [Finset.mem_sdiff, Finset.mem_Ioc, Finset.mem_Ioc, cellIndices, mem_filter, mem_range]
    omega
  have hsum : (∑ n ∈ cellIndices m, numberFieldMangoldt L n) = psiL L m - psiL L (m/2) := by
    rw [he, sum_sdiff_eq_sub (show Ioc 0 (m/2) ⊆ Ioc 0 m by
      intro n hn; simp only [mem_Ioc] at hn ⊢; omega)]
    rfl
  rw [← centeredDedekindPrimeCellSum_eq_splitPrimeCellScore L hm, sum_filter]
  simp only [centeredDedekindPrimeScore, sum_sub_distrib, sum_const, nsmul_eq_mul, mul_one,
    FieldTarget.cellIndices_card, Nat.cast_sub (Nat.div_le_self m 2)]
  have hpart : (∑ n ∈ cellIndices m, if n.Prime then numberFieldMangoldt L n else 0) +
      (∑ n ∈ cellIndices m, if ¬n.Prime then numberFieldMangoldt L n else 0) =
      psiL L m - psiL L (m/2) := by
    rw [← sum_add_distrib, ← hsum]
    exact sum_congr rfl fun n _ => by by_cases hp : n.Prime <;> simp [hp]
  linarith only [hpart]

theorem cells_of_estimate [IsGalois ℚ L] (hp : primeEstimate L) :
    ∃ C ≥ (0:ℝ), ∃ M : ℕ, ∀ m ≥ M,
      centeredSplitPrimeCellScore L m ≤ C * √(m:ℝ) * (log m)^2 := by
  obtain ⟨C,hC,M,h⟩ := hp
  obtain ⟨A,hA,ha⟩ := higher L
  refine ⟨C+C+A, by positivity, max (2*(NumberField.discr L).natAbs) (2*M+4), fun m hm => ?_⟩
  obtain ⟨hcut,hM⟩ := max_le_iff.mp hm
  rw [decompose L hcut]
  have h1 : (1:ℝ) ≤ ((m/2:ℕ):ℝ) := by exact_mod_cast (show 1 ≤ m/2 by omega)
  have h2 : ((m/2:ℕ):ℝ) ≤ m := by exact_mod_cast Nat.div_le_self m 2
  have h3 : 1 ≤ log (m:ℝ) := (le_log_iff_exp_le (by linarith)).mpr
    (exp_one_lt_three.le.trans (by exact_mod_cast (show 3 ≤ m by omega)))
  have hlo := log_nonneg h1
  have hlog := Real.log_le_log (by linarith : (0:ℝ) < ((m/2:ℕ):ℝ)) h2
  have half : psiL L (m/2) - ((m/2:ℕ):ℝ) ≤ C * √(m:ℝ) * (log m)^2 := by
    refine ((le_abs_self _).trans (h (m/2) (by omega))).trans ?_
    gcongr
  have full := (abs_le.mp (h m (by omega))).1
  have hi := (ha m).trans (le_mul_of_one_le_right (by positivity)
    (show 1 ≤ (log m)^2 by nlinarith))
  linarith only [half,full,hi]

theorem area_from_cells (f : ℕ → ℝ) {C U V : ℝ} (hc : 0 ≤ C) (hu : 0 ≤ U) (hv : U ≤ V)
    (hf : ∀ m ∈ cells U V, f m ≤ C * √(m:ℝ) * (log m)^2) :
    pos f U V ≤ C * V^2 * (V-U) := by
  rw [← total_width hu hv, mul_sum, pos, positiveAreaCellSum]
  refine sum_le_sum fun m hm => ?_
  obtain ⟨h1,hlog,hle,hw⟩ := clip_bounds hu hm
  have hlog0 : 0 ≤ log m := log_nonneg (by exact_mod_cast h1)
  have hs : √(m:ℝ) ≤ exp (clippedLogEndpoint U V m / 2) := by
    rw [sqrt_eq_rpow, Real.rpow_def_of_pos (Nat.cast_pos.mpr h1)]
    exact Real.exp_le_exp.mpr (by linarith)
  let l := clippedLogEndpoint U V m
  have hp : max (f m) 0 ≤ C * exp (l/2) * V^2 := by
    refine max_le ((hf m hm).trans ?_) (by positivity)
    dsimp only [l]
    gcongr
  rw [div_mul_eq_mul_div,mul_div_assoc]
  refine (mul_le_mul_of_nonneg_left (cell_kernel_width (U := l) le_rfl
    (sub_nonneg.mp hw)) (le_max_right _ _)).trans ?_
  refine (mul_le_mul_of_nonneg_right hp (mul_nonneg (exp_pos _).le hw)).trans ?_
  have e : exp (l/2) * exp (-l/2) = 1 := by
    rw [← Real.exp_add, show l/2 + -l/2 = 0 by ring, exp_zero]
  change C * exp (l/2) * V^2 * (exp (-l/2) * width U V m) ≤ _
  exact le_of_eq (by linear_combination C * V^2 * width U V m * e)

theorem late_of_prime [IsGalois ℚ L] (hp : primeEstimate L) : late L := by
  obtain ⟨C,hC,M,h⟩ := cells_of_estimate L hp
  intro κ δ hk hd
  let c := C*(1+δ)^2*δ
  have lil : (fun u : ℝ => c*u^3) =o[atTop] fun u => Real.exp (κ*u) := by
    simpa only [Real.rpow_natCast] using
      (isLittleO_rpow_exp_pos_mul_atTop (↑(3 : ℕ)) hk).const_mul_left c
  filter_upwards [eventually_ge_atTop (M:ℝ),lil.bound (by norm_num : (0:ℝ)<1)] with u hu hb
  have hu0 : 0 ≤ u := (Nat.cast_nonneg _).trans hu
  have hv : u ≤ (1+δ)*u := by nlinarith
  have hm : M ≤ ⌊exp u⌋₊ := Nat.le_floor (hu.trans (by linarith [Real.add_one_le_exp u]))
  rw [← GreenFieldPulse.test _ _ _ (Real.exp_pos _)]
  refine (area_from_cells _ hC hu0 hv (fun m hmem =>
    h m (hm.trans (mem_Ico.mp hmem).1))).trans ?_
  have hb' : c*u^3 ≤ exp (κ*u) :=
    (le_abs_self _).trans (by simpa [Real.norm_eq_abs,abs_of_pos (Real.exp_pos _)] using hb)
  exact le_trans (le_of_eq (by dsimp [c]; ring)) hb'

theorem budget_of_late (h : late L) : GreenFieldPulse.budget L := by
  intro κ hk _
  obtain ⟨a,ha⟩ := eventually_atTop.mp (h κ 1 hk one_pos)
  refine ⟨1,one_pos, fun t => ⟨max t (max 0 a), le_max_left _ _,
    (le_max_left _ _).trans (le_max_right _ _), ha _ ((le_max_right _ _).trans (le_max_right _ _))⟩⟩

/-- The sole external analytic implication is explicit. -/
theorem equivalence [IsGalois ℚ L] (pit : DedekindZetaRH L → primeEstimate L) :
    (GreenFieldPulse.budget L ↔ DedekindZetaRH L) ∧
    (GreenFieldPulse.budget L ↔ late L) := by
  have fwd : GreenFieldPulse.budget L → DedekindZetaRH L :=
    fun h => dedekindRH_of_centered_split_area L ((GreenFieldPulse.criterion L).mp h)
  have rev := fun h => late_of_prime L (pit h)
  exact ⟨⟨fwd,fun h => budget_of_late L (rev h)⟩,⟨fun h => rev (fwd h),budget_of_late L⟩⟩

#print axioms higher
#print axioms decompose
#print axioms cells_of_estimate
#print axioms area_from_cells
#print axioms late_of_prime
#print axioms budget_of_late
#print axioms equivalence
end RouteA
