import OrbSupport
import OrbOwn

/-! Direct exclusion of smoothed excess at every base. -/
noncomputable section
namespace PrimeOrb.LipschitzTest
open Filter Real Finset MeasureTheory NumberField
open OrbArithmetic.Points OrbArithmetic.Sharp
open OAI.NumberTheory.ExtendedRiemannHypothesis Primes
open scoped Classical Topology
set_option maxHeartbeats 1200000
set_option maxRecDepth 6000
set_option linter.concreteInstances false

open FieldTarget OrbArithmetic.Common
open FieldTarget.LiuOneWeight (θ)
variable {K : Type} [Field K] [NumberField K] [IsGalois ℚ K]
    {ι : Type} [Fintype ι]

theorem allowance {b m : ℕ} {D : ℝ} (hb : 1 < b) (hm : 0 < m) (hd : D ≤ b) :
    D * slack b m ≤ (b:ℝ)/m := by
  have h : (1:ℝ) ≤ b := by exact_mod_cast hb.le
  have bp := zero_lt_one.trans_le h
  have mp : 0 < (m:ℝ) := by exact_mod_cast hm
  rw [slack,← mul_div_assoc,mul_one,div_le_div_iff₀ (by positivity) mp,← mul_assoc]
  exact (mul_le_mul_of_nonneg_right hd mp.le).trans
    (le_mul_of_one_le_right (by positivity) (one_le_pow₀ h))

/-- The onset can depend on the cofinite change, the overfield and J.
The period, translate and test are quantified *after* the onset. -/
theorem transported (d : ℕ) (hd : 0 < d) (w : Weight) (g : ι → Gal(K/ℚ)) (a : ι → ℝ)
    (pos : ∀ i, 0 ≤ a i) (one : ∑ i, a i = 1)
    (same : ∀ᶠ p in Filter.cofinite, w p = ((Module.finrank ℚ K:ℝ)/d) *
      OrbArithmetic.Common.blend g a p) (J : ℕ) :
    ∀ᶠ b : ℕ in atTop, ∀ L : ℝ, 0 < L → ∀ W : ℝ → ℝ, Test L W →
      ∀ s ∈ Set.Icc (1 / (b:ℝ)) (b:ℝ),
      (∑' p, w p * part b (b^J) s W p) ≤ L / d + (b:ℝ)/(b^J:ℕ) := by
  obtain ⟨N,hN⟩ := ((eventually_cofinite.mp same).image Subtype.val).bddAbove
  let D := (Module.finrank ℚ K:ℝ)/d
  have hp : (0:ℝ) < Module.finrank ℚ K := by exact_mod_cast Module.finrank_pos
  have dp : (0:ℝ) < d := by exact_mod_cast hd
  have dp' : 0 < D := div_pos hp dp
  filter_upwards [convex K J,eventually_gt_atTop 1,eventually_gt_atTop N,
    tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop D)]
    with b cap hb n big L hl W test s hs
  have hm : 0 < b^J := by positivity
  rw [finite hb hm hs]
  calc
    _ = D * ∑ p ∈ frame b (b^J), OrbArithmetic.Common.blend g a p * part b (b^J) s W p := by
      rw [mul_sum]
      refine sum_congr rfl fun p he => ?_
      have eq : w p = D * OrbArithmetic.Common.blend g a p := by
        by_contra ne
        exact n.not_ge ((past hb hm p he).trans (hN (Set.mem_image_of_mem _ ne)))
      rw [eq,mul_assoc]
    _ ≤ D * (L/Module.finrank ℚ K + slack b (b^J)) :=
      mul_le_mul_of_nonneg_left (cap L hl W test s ι g a pos one) dp'.le
    _ ≤ _ := by
      have eq : D * (L/Module.finrank ℚ K) = L/d := by unfold D; field_simp
      rw [mul_add,eq]
      exact add_le_add le_rfl (allowance hb hm big)

/-- The original two-unit Liu test, simultaneously at all bases, for any field. -/
theorem direct (k : Type) [Field k] [NumberField k] (J : ℕ) :
    ∀ᶠ b : ℕ in atTop, ∀ L : ℝ, 0 < L → ∀ W : ℝ → ℝ, Test L W →
      ∀ s ∈ Set.Icc (1 / (b:ℝ)) (b:ℝ),
      (∑' p, LiuOneWeight.weight k p * part b (b^J) s W p) ≤ L / 2 + (b:ℝ)/(b^J:ℕ) := by
  let K := RationalNormalClosure k
  let i := algebraMap k K
  let : Fintype Gal(K/ℚ) := Fintype.ofFinite _
  have ht := LiuOneWeight.range.1.le
  have hu : θ < 1 := LiuOneWeight.range.2.trans_lt (by norm_num)
  simpa only [Nat.cast_ofNat] using
    transported 2 (by decide) _ id (Embedded.coefficient i θ)
      (fun g => (Embedded.coefficient_pos _ ht hu g).le) (Embedded.mass_one _ ht hu)
      (Intrinsic.same i) J

theorem all_bases (k : Type) [Field k] [NumberField k] (J : ℕ) (hj : 0 < J) :
    ∀ᶠ b : ℕ in atTop, ∀ q : ℕ, 1 < q → ∀ c : ℝ, 0 < c →
      ¬ ∃ H, RegularH b (b^J) c H ∧ Smoothed b (b^J) q H 2 (LiuOneWeight.weight k) := by
  filter_upwards [direct k J,eventually_gt_atTop 1] with b small hb q hq c hc
  rintro ⟨H,reg,W,pos,lip,per,high⟩
  have hm : (1:ℝ) < ((b^J:ℕ):ℝ) := by exact_mod_cast one_lt_pow₀ hb hj.ne'
  have h : (0:ℝ) < H.card := (mul_pos hc (log_pos hm)).trans_le reg.le_card
  have nn : 0 < H.intervals.card := by exact_mod_cast h
  obtain ⟨i,hi⟩ := Finset.card_pos.mp nn
  have mem := H.interval_subset hi (Set.left_mem_Icc.mpr (H.lt i hi).le)
  have test := make pos lip per
  have out := small _ (log_pos (by exact_mod_cast hq : (1:ℝ) < q)) _ test i.1 (reg.subset mem)
  have hbad := (high i.1 mem).trans out
  rw [Nat.cast_ofNat] at hbad
  have hp : 0 < (b:ℝ)/((b^J:ℕ):ℝ) := by positivity
  linarith only [hp,hbad]

theorem two (k : Type) [Field k] [NumberField k] :
    LiuLayer.SmoothCap (LiuOneWeight.weight k) 2 := by
  apply Filter.Eventually.frequently
  filter_upwards [eventually_gt_atTop 0] with J hj c hc
  exact ⟨2,by decide,((all_bases k J hj).mono (fun _ h => h 2 (by decide) c hc)).frequently⟩

theorem field (k : Type) [Field k] [NumberField k] :
    ArtinPrimitiveRootsConjecture.DedekindZetaRH k := Intrinsic.receive (two k)

#print axioms allowance
#print axioms transported
#print axioms direct
#print axioms all_bases
#print axioms two
#print axioms field
end PrimeOrb.LipschitzTest
