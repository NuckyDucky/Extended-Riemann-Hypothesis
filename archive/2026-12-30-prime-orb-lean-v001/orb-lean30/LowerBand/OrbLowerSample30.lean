import OrbitDenseRound
import Mathlib.NumberTheory.Chebyshev

/-!
# Both signs on every translated prime window

I use the finite choice, energy and shift lemmas in the Orbit sources
with OpenAI math's Primes.Round.Mesh. Each test and its complement
are charged to the second moment of the largest score in each row.
I normalize a tail at p by √p before counting the tests.
-/
noncomputable section
namespace PrimeOrb.Lower30
open FieldTarget Real Finset Filter
open FieldTarget.OrbitExposure (center)
open OAI.NumberTheory.ExtendedRiemannHypothesis.Primes
open OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Round
open scoped Classical
set_option maxHeartbeats 1200000
set_option maxRecDepth 6200
variable {B R U V M δ C E : ℝ} {N : ℕ}

private theorem logs {z : ℝ} (hz : 0 < z) (P : Finset Nat.Primes)
    (h : ∀ p ∈ P, (p.val:ℝ) ≤ z) :
    ∑ p ∈ P, log p.val ≤ 4*z := by
  have hu := Chebyshev.theta_le_log4_mul_x hz.le
  refine le_trans ?_ (hu.trans (mul_le_mul_of_nonneg_right (log_le_self (by norm_num)) hz.le))
  unfold Chebyshev.theta
  let f : Nat.Primes → ℕ := fun p => p.val
  have eq : (∑ n ∈ P.image f, log n) = ∑ p ∈ P, log p.val :=
    sum_image (Nat.Primes.coe_nat_injective.injOn)
  rw [← eq]
  apply sum_le_sum_of_subset_of_nonneg
  · intro n hn
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hn
    exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨p.property.pos,(Nat.le_floor_iff hz.le).mpr (h p hp)⟩,
      p.property⟩
  · intro n hn _
    exact log_nonneg (by exact_mod_cast (mem_filter.mp hn).2.pos)

/-- The bound holds for any finite subset of the tail. -/
theorem square_tail {z : ℝ} (hz : 0 < z) (P : Finset Nat.Primes)
    (h : ∀ p ∈ P, z ≤ (p.val:ℝ)) :
    ∑ p ∈ P, log p.val / (p.val:ℝ)^2 ≤ 16/z := by
  induction P using Finset.strongInductionOn generalizing z with | _ P ih
  rcases P.eq_empty_or_nonempty with hP|hP
  · rw [hP,sum_empty]
    positivity
  obtain ⟨p,hp,hmin⟩ := P.exists_min_image (fun p => (p.val:ℝ)) hP
  let y : ℝ := p.val
  have hy : 0 < y := hz.trans_le (h p hp)
  let A := P.filter fun r => (r.val:ℝ) < 2*y
  let D := P.filter fun r => ¬ (r.val:ℝ) < 2*y
  have hD : D ⊂ P := by
    refine ⟨filter_subset _ _,fun e => (mem_filter.mp (e hp)).2 ?_⟩
    change y < 2*y
    linarith
  have hi := ih D hD (z := 2*y) (by positivity)
    (fun r hr => le_of_not_gt (mem_filter.mp hr).2)
  have lo : ∑ r ∈ A, log r.val / (r.val:ℝ)^2 ≤ 4*(2*y)/y^2 := by
    calc
      _ ≤ ∑ r ∈ A, log r.val / y^2 := by
        apply sum_le_sum
        intro r hr
        exact div_le_div_of_nonneg_left (log_nonneg (by exact_mod_cast r.property.pos))
          (by positivity) (pow_le_pow_left₀ hy.le (hmin r (mem_filter.mp hr).1) _)
      _ ≤ _ := by
        rw [← sum_div]
        exact div_le_div_of_nonneg_right (logs (by positivity) A
          (fun r hr => (mem_filter.mp hr).2.le)) (by positivity)
  rw [← sum_filter_add_sum_filter_not P (fun r => (r.val:ℝ) < 2*y)]
  refine (add_le_add lo hi).trans (le_trans ?_
    (div_le_div_of_nonneg_left (by norm_num) hz (h p hp) : (16:ℝ)/y ≤ 16/z))
  field_simp
  norm_num

def scaled (w : Nat.Primes → ℝ) (p r : Nat.Primes) : ℝ :=
  if p.val ≤ r.val then √(p.val:ℝ)*w r else 0

theorem scaled_bound (P : Finset Nat.Primes) (w : Nat.Primes → ℝ)
    (hw : ∀ p, 0 ≤ w p) (hw' : ∀ p, w p ≤ 3*log p.val/p.val)
    (hU : 0 < log U) (hp : ∀ r ∈ P, (r.val:ℝ) ≤ U) (p : Nat.Primes) :
    ∑ r ∈ P, (scaled w p r)^2 ≤ 144*log U := by
  let S := P.filter fun r => p.val ≤ r.val
  have pos : 0 < (p.val:ℝ) := by exact_mod_cast p.property.pos
  have ht := square_tail pos S fun r hr => Nat.cast_le.mpr (mem_filter.mp hr).2
  have eq : (∑ r ∈ P, (scaled w p r)^2) = ∑ r ∈ S, (scaled w p r)^2 := by
    refine (sum_subset (filter_subset _ _) ?_).symm
    intro r hr hn
    have ne : ¬ p.val ≤ r.val := fun e => hn (mem_filter.mpr ⟨hr,e⟩)
    simp [scaled,ne]
  rw [eq]
  calc
    _ ≤ ∑ r ∈ S, (p.val:ℝ)*9*log U*(log r.val/(r.val:ℝ)^2) := by
      apply sum_le_sum
      intro r hr
      obtain ⟨h,k⟩ := mem_filter.mp hr
      have r0 : 0 < (r.val:ℝ) := by exact_mod_cast r.property.pos
      have rl : 0 ≤ log r.val := log_nonneg (by exact_mod_cast r.property.pos)
      rw [scaled,ite_eq_left k,mul_pow,Real.sq_sqrt pos.le]
      refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (hw r) (hw' r) 2) pos.le).trans ?_
      calc
        _ = (p.val:ℝ)*9*log r.val*(log r.val/(r.val:ℝ)^2) := by ring
        _ ≤ _ := by
          have := log_le_log r0 (hp r h)
          gcongr
    _ ≤ _ := by
      rw [← mul_sum]
      refine (mul_le_mul_of_nonneg_left ht (by positivity : 0 ≤ (p.val:ℝ)*9*log U)).trans_eq ?_
      field_simp
      ring

/-- One assignment for both signs. The hypothesis on row maxima can be
tested on arbitrary deterministic assignments in the same action set. -/
theorem both {τ : Type*} (T : Finset τ) {K : Finset ℤ} (hK : K.Nonempty)
    (s : Fin N → ℤ → τ → ℝ) (u : Fin N → ℤ → ℝ)
    (hu : ∀ i, ∀ k ∈ K, 0 ≤ u i k) (full : ∀ i, ∑ k ∈ K, u i k = 1)
    (hs : ∀ i, ∀ k ∈ K, ∀ t ∈ T, 0 ≤ s i k t)
    (hV : ∀ t ∈ T, ∀ a : Fin N → ℤ, (∀ i, a i ∈ K) →
      (∑ i, (s i (a i) t)^2/2) ≤ V)
    (hc : (T.card:ℝ)*2 ≤ exp (E - V)) :
    ∃ a : Fin N → ℤ, (∀ i, a i ∈ K) ∧ ∀ t ∈ T,
      |(∑ i, s i (a i) t) - ∑ i, ∑ k ∈ K, u i k * s i k t| ≤ E := by
  choose b hb hm using fun (t : τ) (i : Fin N) =>
    K.exists_max_image (fun k => s i k t) hK
  let d (t : τ) (i : Fin N) := s i (b t i) t
  let D := T ×ˢ (univ : Finset Bool)
  let v (i : Fin N) (k : ℤ) (j : τ × Bool) :=
    if j.2 then s i k j.1 else d j.1 i - s i k j.1
  have rng (i : Fin N) (k : ℤ) (hk : k ∈ K) (j : τ × Bool) (hj : j ∈ D) :
      v i k j ∈ Set.Icc 0 (d j.1 i) := by
    have a := hs i k hk j.1 (mem_product.mp hj).1
    have c : s i k j.1 ≤ d j.1 i := hm j.1 i k hk
    unfold v
    split
    · exact ⟨a,c⟩
    · exact ⟨sub_nonneg.mpr c,sub_le_self _ a⟩
  have cost : (∑ j ∈ D, exp ((∑ i, ∑ k ∈ K, u i k * (((1:ℝ) * v i k j)^2/2))
      - 1*E)) ≤ 1 := by
    calc
      _ ≤ ∑ _j ∈ D, exp (-(E-V)) := by
        apply sum_le_sum
        intro j hj
        have le : (∑ i, ∑ k ∈ K, u i k * (((1:ℝ)*v i k j)^2/2)) ≤ V := by
          refine le_trans ?_ (hV j.1 (mem_product.mp hj).1 (b j.1) (hb j.1))
          apply sum_le_sum
          intro i _
          calc
            _ ≤ ∑ k ∈ K, u i k * ((d j.1 i)^2/2) := by
              apply sum_le_sum
              intro k hk
              rw [one_mul]
              exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right
                (pow_le_pow_left₀ (rng i k hk j hj).1 (rng i k hk j hj).2 _) (by norm_num))
                (hu i k hk)
            _ = _ := by rw [← sum_mul,full,one_mul]
        exact exp_le_exp.mpr (by linarith only [le])
      _ ≤ 1 := by
        rw [sum_const,nsmul_eq_mul,exp_neg,← div_eq_mul_inv,div_le_iff₀ (exp_pos _),one_mul]
        simpa [D] using hc
  obtain ⟨a,ha,h⟩ := OrbitChoice.moments D hK v u (fun _ => 1) (fun _ => E)
    hu (fun i => (full i).le) (fun i k hk j hj => (rng i k hk j hj).1)
    (fun _ _ => one_pos) cost
  refine ⟨a,ha,fun t ht => abs_le.mpr ?_⟩
  have lo := h (t,true) (mk_mem_product ht (mem_univ _))
  have hi := h (t,false) (mk_mem_product ht (mem_univ _))
  simp only [v,ite_true] at lo
  simp only [v,Bool.false_eq_true,ite_false,mul_sub,sum_sub_distrib,← sum_mul,full,one_mul] at hi
  constructor <;> linarith only [lo,hi]

/-- One painting controls the normalized error for every shift and every
lower cutoff, even if the cutoff is specified after observing the shift. -/
theorem sample (g : Mesh B N) (P : Finset Nat.Primes) (x w : Nat.Primes → ℝ)
    (K : Finset ℤ) (hK : K.Nonempty) (u : Fin N → ℤ → ℝ)
    (hu : ∀ i, ∀ k ∈ K, 0 ≤ u i k) (full : ∀ i, ∑ k ∈ K, u i k = 1)
    (hw : ∀ p, 0 ≤ w p) (hw' : ∀ p, w p ≤ 3*log p.val/p.val)
    (hδ : 0 < δ) (hU : 0 < U) (hz : 0 < log U) (hp : ∀ r ∈ P, (r.val:ℝ) ≤ U)
    (hspace : ∀ p ∈ P, ∀ r ∈ P, p ≠ r → 1/U ≤ |x p - x r|)
    (hc : (((2*(N*K.card*P.card)+1:ℕ):ℝ)*P.card)*2 ≤
      exp (E - (1:ℝ)^2/2*((2*(B/N)*U+1)*(144*log U)))) :
    ∃ a : Fin N → ℤ, (∀ i, a i ∈ K) ∧ ∀ t : ℝ, ∀ p ∈ P,
      |(∑ i, g.score P x (scaled w p) δ i (a i) t) -
        ∑ i, ∑ k ∈ K, u i k * g.score P x (scaled w p) δ i k t| ≤ E := by
  obtain ⟨T,hT,heq⟩ := ShiftRank.events g P x K δ
  let s (i : Fin N) (k : ℤ) (j : ℝ × Nat.Primes) := g.score P x (scaled w j.2) δ i k j.1
  have hc' : (((T ×ˢ P).card:ℝ)*2) ≤ exp (E - (1:ℝ)^2/2*((2*(B/N)*U+1)*(144*log U))) := by
    rw [card_product,Nat.cast_mul]
    exact le_trans (by gcongr) hc
  have nonneg (i) (k) (_ : k ∈ K) (j) (_ : j ∈ T ×ˢ P) : 0 ≤ s i k j := by
    apply sum_nonneg
    intro r _
    have h : 0 ≤ scaled w j.2 r := by
      unfold scaled
      split <;> [exact mul_nonneg (sqrt_nonneg _) (hw r); exact le_rfl]
    split <;> [exact h; exact le_rfl]
  have cost (j) (hj : j ∈ T ×ˢ P) (a : Fin N → ℤ) (ha : ∀ i, a i ∈ K) :
      (∑ i, (s i (a i) j)^2/2) ≤ (1:ℝ)^2/2*((2*(B/N)*U+1)*(144*log U)) := by
    let v (i : Fin N) (k : ℤ) : ℝ := if k = a i then 1 else 0
    have hB := g.period_pos
    have h := (OrbitDenseEnergy.budget (θ := 1) g P x (scaled w j.2) K v
      (fun _ _ _ => by unfold v; split <;> norm_num)
      (fun i => by simp [v,ha i]) hδ hU hspace j.1).trans
      (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
        (scaled_bound P w hw hw' hz hp j.2) (by positivity)) (by positivity))
    simpa [v,ite_mul,ha,s] using h
  obtain ⟨a,ha,H⟩ := both (T ×ˢ P) hK s u hu full nonneg cost hc'
  refine ⟨a,ha,fun t p hp' => ?_⟩
  obtain ⟨y,hy,eq⟩ := heq t
  have he : (∑ i, g.score P x (scaled w p) δ i (a i) t) = ∑ i, s i (a i) (y,p) :=
    sum_congr rfl fun i _ => eq _ i _ (ha i)
  have hf : (∑ i, ∑ k ∈ K, u i k * g.score P x (scaled w p) δ i k t) =
      ∑ i, ∑ k ∈ K, u i k * s i k (y,p) :=
    sum_congr rfl fun i _ => sum_congr rfl fun k hk => congrArg (u i k * ·) (eq _ i k hk)
  rw [he,hf]
  exact H _ (mk_mem_product hy hp')

#print axioms square_tail
#print axioms scaled_bound
#print axioms both
#print axioms sample
end PrimeOrb.Lower30
