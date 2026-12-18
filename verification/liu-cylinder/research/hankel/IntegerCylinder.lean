import CylinderThesis
import Mathlib.Analysis.SpecificLimits.Normed

/-! Discrete tests at log norm 2n. An off-line zero forces one fixed
integer polynomial to violate the test at every sufficiently late index.
Only the first n+1 coefficients are read at stage n. -/
noncomputable section
namespace FieldTarget.CylinderThesis

open Filter Topology NumberField ArtinPrimitiveRootsConjecture Finset
open NewtonReview.SquareTest NewtonReview.SquareTest.PrimeExpansion
open NewtonReview.SquareTest.PoleShift NewtonReview.SquareTest.EndpointReview

def liftInt (z : ℕ → ℤ) (i : ℕ) : ℝ := (z i : ℝ)

theorem denominators (N : ℕ) (q : ℕ → ℚ) :
    ∃ D : ℕ, 1 ≤ D ∧ ∃ z : ℕ → ℤ, (∀ i ≥ N, z i = 0) ∧
      ∀ i < N, liftInt z i = (D : ℝ) * (q i : ℝ) := by
  let D := ∏ i ∈ range N, (q i).den
  have hd : 0 < D := prod_pos fun i _ => (q i).den_pos
  let z := fun i => if i < N then ((D / (q i).den : ℕ) : ℤ) * (q i).num else 0
  refine ⟨D,hd,z,fun i hi => ite_eq_right (not_lt.mpr hi),?_⟩
  intro i hi
  have ht : (q i).den ∣ D := dvd_prod_of_mem (fun i => (q i).den) (mem_range.mpr hi)
  have he : (↑(D / (q i).den : ℕ) : ℝ) * (q i).den = (D:ℝ) := by
    exact_mod_cast Nat.div_mul_cancel ht
  have hp : ((q i).den : ℝ) ≠ 0 := (Nat.cast_pos.mpr (q i).den_pos).ne'
  simp only [liftInt,z,ite_eq_left hi,Int.cast_mul,Int.cast_natCast,Rat.cast_def]
  field_simp
  linear_combination (↑(q i).num : ℝ) * he

variable (K : Type) [Field K] [NumberField K]

theorem continuous_fresh (N : ℕ) : Continuous (fresh K N) := by
  change Continuous fun p => fresh K N p
  simp_rw [← difference_value]
  unfold PrimeExpansion.reading
  fun_prop

theorem rational_deficit (hn : ¬ DedekindZetaRH K) {M : ℝ} :
    ∃ N : ℕ, ∃ q : ℕ → ℚ, fresh K N (fun i => (q i : ℝ)) < -M := by
  have hb : ¬ uniformFloor K (M+1) := fun h => hn (field_of_floor K h)
  unfold uniformFloor at hb
  obtain ⟨N,hN⟩ := not_forall.mp hb
  obtain ⟨p,hp'⟩ := not_forall.mp hN
  have h := not_frequently.mp hp'
  have hp : fresh K N p ≤ -(M+1) := le_of_tendsto
    (finite_limit K N p 1) (h.mono fun n h => le_of_not_ge h)
  have hd : DenseRange (fun q : ℕ → ℚ => fun i => (q i : ℝ)) :=
    DenseRange.piMap (X := fun _ : ℕ => ℚ) (Y := fun _ : ℕ => ℝ)
      (f := fun _ => ((↑) : ℚ → ℝ)) (fun _ => Rat.denseRange_cast)
  exact ⟨N,hd.exists_mem_open (isOpen_lt (continuous_fresh K N) continuous_const)
    ⟨p,show fresh K N p < -M by linarith⟩⟩

theorem integer_deficit (hn : ¬ DedekindZetaRH K) {M : ℝ} (hM : 0 ≤ M) :
    ∃ N : ℕ, ∃ z : ℕ → ℤ, (∀ i ≥ N, z i = 0) ∧ fresh K N (liftInt z) < -M := by
  obtain ⟨N,q,hq⟩ := rational_deficit K (M := M) hn
  obtain ⟨D,hD,z,hz,he⟩ := denominators N q
  refine ⟨N,z,hz,?_⟩
  let p := fun i => (q i : ℝ)
  have hh : fresh K N (liftInt z) = fresh K N ((D:ℝ) • p) := by
    rw [← difference_value,← difference_value]
    unfold PrimeExpansion.reading
    refine sum_congr rfl fun i hi => sum_congr rfl fun j hj => ?_
    rw [he i (mem_range.mp hi),he j (mem_range.mp hj)]
    rfl
  have hscale : fresh K N ((D:ℝ) • p) = (D:ℝ)^2 * fresh K N p := by
    simp only [fresh,scale_Q]
    ring
  have hd : (1:ℝ) ≤ D := by exact_mod_cast hD
  have hp : fresh K N p < -M := hq
  rw [hh,hscale]
  have hs : 1 ≤ (D:ℝ)^2 := one_le_pow₀ hd
  have ht := mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hs)
    (by linarith : fresh K N p ≤ 0)
  linarith only [hp,ht]

def Admitted (z : ℕ → ℤ) (n : ℕ) : Prop :=
  (99/100)^n * energy (n+1) (liftInt z) ≤ 1

def Gap (z : ℕ → ℤ) (n : ℕ) : ℝ :=
  archValue K (n+1) (liftInt z) - part K (2*n) (n+1) (liftInt z)

def IntegerTest (n : ℕ) : Prop :=
  ∀ z : ℕ → ℤ, Admitted z n → -1 ≤ Gap K z n

theorem eventual_integer_test (h : DedekindZetaRH K) :
    ∀ᶠ n : ℕ in atTop, IntegerTest K n := by
  filter_upwards [eventual_test K h] with n hn z hz
  unfold Admitted at hz
  unfold Gap
  linarith only [hn (liftInt z), hz]

theorem fixed_failure (hn : ¬ DedekindZetaRH K) {M : ℝ} (hM : 0 ≤ M) :
    ∃ N : ℕ, ∃ z : ℕ → ℤ, (∀ i ≥ N, z i = 0) ∧
      ∀ᶠ n : ℕ in atTop, Admitted z n ∧ Gap K z n < -M := by
  obtain ⟨N,z,hz,h⟩ := integer_deficit K hn hM
  refine ⟨N,z,hz,?_⟩
  have he : keep N (liftInt z) = liftInt z := by
    ext i
    by_cases hi : i < N
    · simp [keep,hi]
    · simp [keep,hi,liftInt,hz i (le_of_not_gt hi)]
  have ht := (tendsto_pow_atTop_nhds_zero_of_lt_one
    (by norm_num : (0:ℝ) ≤ 99/100) (by norm_num)).mul_const (energy N (liftInt z))
  rw [zero_mul] at ht
  have hg : Tendsto (Gap K z) atTop (𝓝 (fresh K N (liftInt z))) := by
    have hh : Gap K z = finiteGap K N (liftInt z) 0 := by
      funext n
      simp only [finiteGap,bump,zero_mul,zero_smul,add_zero,he,Gap]
    rw [hh]
    exact finite_limit K N (liftInt z) 0
  filter_upwards [eventually_ge_atTop N,ht.eventually_lt_const zero_lt_one,
    hg.eventually_lt_const h] with n hN he' hd
  refine ⟨?_,hd⟩
  have hh := energy_keep (hN.trans (Nat.le_succ n)) (liftInt z)
  rw [he] at hh
  unfold Admitted
  rw [hh]
  exact he'.le

theorem field_iff_integer : DedekindZetaRH K ↔ ∃ᶠ n : ℕ in atTop, IntegerTest K n := by
  refine ⟨fun h => (eventual_integer_test K h).frequently,fun h => ?_⟩
  by_contra hn
  obtain ⟨_,z,_,hz⟩ := fixed_failure K hn (show (0:ℝ) ≤ 1 by norm_num)
  obtain ⟨n,ht,ha,hg⟩ := (h.and_eventually hz).exists
  exact hg.not_ge (ht z ha)

end FieldTarget.CylinderThesis
end
#print axioms FieldTarget.CylinderThesis.fixed_failure
#print axioms FieldTarget.CylinderThesis.field_iff_integer
