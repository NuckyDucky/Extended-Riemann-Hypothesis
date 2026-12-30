import XiVariation
import XiTent
import LiuNewtonTail
noncomputable section
namespace XiReduced
open FieldTarget FieldTarget.Newton FieldTarget.CylinderThesis.TurnPulse
open DedekindZetaZeroFree.Odlyzko NumberField IsDedekindDomain Real Finset Filter Topology
open FieldTarget.NewtonReview.SquareTest.PrimeExpansion
open scoped Classical
theorem continuous_P (a : ℕ → ℝ) : Continuous (XiVariation.P a) := by
  rw [continuous_iff_continuousAt]
  intro x
  let N := ⌊2*(x+1)⌋₊
  let f := fun y : ℝ => log 2/2*y - ∑ m ∈ Icc 1 N, a m * tent (1/2) (y/m)
  have hc : Continuous f := by
    unfold f tent
    fun_prop
  apply hc.continuousAt.congr
  filter_upwards [gt_mem_nhds (show x < x+1 by linarith)] with y hy
  change y < x+1 at hy
  unfold f XiVariation.P
  congr 1
  symm
  apply sum_subset
  · exact Icc_subset_Icc le_rfl (Nat.floor_mono (by linarith : 2*y ≤ 2*(x+1)))
  · intro m hm hn
    have h1 := (mem_Icc.mp hm).1
    have h2 : ⌊2*y⌋₊ < m := lt_of_not_ge (fun h => hn (mem_Icc.mpr ⟨h1,h⟩))
    have hm' : 0 < (m:ℝ) := by exact_mod_cast (show 0 < m by omega)
    have h3 : 2*y < m := lt_of_not_ge (fun h => h2.not_ge (Nat.le_floor h))
    have h4 : y/m ≤ 1/2 := (div_le_iff₀ hm').mpr (by linarith)
    unfold tent
    rw [max_eq_left ((min_le_left _ _).trans (sub_nonpos.mpr h4)), mul_zero]

variable (K : Type) [Field K] [NumberField K]
def a (B m : ℕ) : ℝ := if hp : Nat.Prime m then
  if B < m then (singles K ⟨m,hp⟩ : ℝ) * Real.log m else 0 else 0

theorem a_nonneg (B m : ℕ) : 0 ≤ a K B m := by
  unfold a
  split_ifs with hp h
  · exact mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg (by exact_mod_cast hp.one_le))
  all_goals exact le_rfl

theorem a_le (B m : ℕ) : a K B m ≤ (Module.finrank ℚ K : ℝ) * Real.log m := by
  have hm : 0 ≤ Real.log m := by
    rcases m with _|m
    · simp
    exact Real.log_nonneg (by exact_mod_cast Nat.succ_pos m)
  unfold a
  split_ifs with hp h
  · exact mul_le_mul_of_nonneg_right (by exact_mod_cast singles_le K ⟨m,hp⟩) hm
  all_goals exact mul_nonneg (Nat.cast_nonneg _) hm

def emb : Fiber K ↪ Powers K :=
  ⟨fun x => sitesEquiv K (x,0), fun _ _ h => congrArg Prod.fst ((sitesEquiv K).injective h)⟩
theorem Z_le (B : ℕ) (u : ℝ) : XiTent.Z K u ≤ XiVariation.P (a K B) (Real.exp u) := by
  rw [XiTent.finiteZ, XiVariation.P, XiTent.c]
  apply sub_le_sub_left
  let S := Icc 1 ⌊2*exp u⌋₊
  let R : Finset Nat.Primes := S.preimage Subtype.val Nat.Primes.coe_nat_injective.injOn
  let J := R.filter (fun p => B < p.val)
  let D := fun p : Nat.Primes => (univ : Finset (RationalPrimeFiber K p)).filter
    (fun v => degree K ⟨p,v⟩ = 1)
  let f := fun m : ℕ => a K B m * tent (1/2) (exp u/m)
  let F := fun v : Powers K => Real.log (primeIdealNorm K v.1) * tent (1/2) (exp (u-rate K v))
  have hn (x : Fiber K) (hx : degree K x = 1) :
      Real.log (primeIdealNorm K ((emb K) x).1) = Real.log x.1.val := by
    change Real.log (primeIdealNorm K (rationalPrimeFiberEquiv K x)) = _
    rw [site_norm, hx, Nat.cast_one, one_mul]; rfl
  have hr (x : Fiber K) (hx : degree K x = 1) :
      rate K (emb K x) = Real.log x.1.val := by
    change (((0:ℕ):ℝ)+1)*Real.log (primeIdealNorm K ((emb K) x).1) = _
    rw [hn x hx]; norm_num
  have hi : J.image (fun p : Nat.Primes => p.val) ⊆ S := by
    intro m hm
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hm
    exact mem_preimage.mp (mem_filter.mp hp).1
  calc
    ∑ m ∈ S, f m = ∑ m ∈ J.image (fun p : Nat.Primes => p.val), f m := by
      symm
      refine sum_subset hi ?_
      intro m hm h
      by_cases hp : Nat.Prime m
      · have hB : ¬ B < m := fun hB => h (mem_image.mpr
          ⟨⟨m,hp⟩,mem_filter.mpr ⟨mem_preimage.mpr hm,hB⟩,rfl⟩)
        simp [f,a,hp,hB]
      · simp [f,a,hp]
    _ = ∑ v ∈ (J.sigma D).map (emb K), F v := by
      erw [sum_image (show Function.Injective (fun p : Nat.Primes => p.val) from Nat.Primes.coe_nat_injective).injOn, sum_map, sum_sigma]
      apply sum_congr rfl
      intro p hp
      have hB := (mem_filter.mp hp).2
      have he : singles K p = (D p).card := by
        simp [D,singles]
      have eq : ∀ v ∈ D p, F (emb K ⟨p,v⟩) = Real.log p.val * tent (1/2) (exp u/p.val) := by
        intro v hv
        have hd : degree K ⟨p,v⟩ = 1 := (mem_filter.mp hv).2
        unfold F
        rw [hn _ hd, hr _ hd, exp_sub,exp_log (by exact_mod_cast p.property.pos : 0 < (p.val:ℝ))]
      rw [sum_congr rfl eq, sum_const, nsmul_eq_mul]
      simp only [f,a,dite_eq_left p.property,ite_eq_left hB,← he,mul_assoc]; rfl
    _ ≤ ∑ v ∈ throughRate K (u+log 2), F v := by
      apply sum_le_sum_of_subset_of_nonneg
      · intro v hv
        obtain ⟨⟨p,w⟩,hw,rfl⟩ := mem_map.mp hv
        obtain ⟨hp,hd⟩ := mem_sigma.mp hw
        have hd' : degree K ⟨p,w⟩ = 1 := (mem_filter.mp hd).2
        have hp' : p.val ∈ S := mem_preimage.mp (mem_filter.mp hp).1
        have he := (Nat.le_floor_iff (by positivity : 0 ≤ 2*exp u)).mp (mem_Icc.mp hp').2
        rw [mem_throughRate, hr _ hd']
        apply (Real.log_le_iff_le_exp (by exact_mod_cast p.property.pos : 0 < (p.val:ℝ))).mpr
        rw [exp_add,exp_log (by norm_num : (0:ℝ)<2), mul_comm]; exact he
      · intro v _ _
        exact mul_nonneg (Real.log_nonneg (by exact_mod_cast (one_lt_primeIdealNorm K v.1).le))
          (le_max_left _ _)
#print axioms continuous_P
#print axioms a_nonneg
#print axioms a_le
#print axioms Z_le
end XiReduced
