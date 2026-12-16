import LiuRingLoss

/-! Add a known reference in the nonsplit direction before measuring
the squared length. It separates the two orders uniformly, including
the quadratic case. No primes are added to the sum. -/
noncomputable section
namespace FieldTarget.RingPaint
open Real Filter Topology LiuAverage LiuDifference LiuPrime Spire NumberField
open scoped Classical

/-- Translate the painted sum while its direction is still available. -/
def anchored (A : ℝ) (u v z : Vec) :=
  ((A+2)^2*square u - square (z+(2:ℝ) • u)) / square (u-v)

theorem shift_product (N S : ℝ) {u v : Vec} (hs : square u = square v)
    (h : u ≠ v) : anchored (N+S) u v (N • u + S • v) = (N+2)*S := by
  rw [anchored,div_eq_iff (chord_pos h).ne']
  simp only [square,Prod.fst_add,Prod.snd_add,Prod.fst_sub,Prod.snd_sub,
    Prod.smul_fst,Prod.smul_snd,smul_eq_mul] at *
  linear_combination (S^2+(N+2)*S) * hs

theorem anchored_cost {c N S E C : ℝ} (hn : 0 ≤ N) (hs : 0 ≤ S)
    (ha : N+S ≤ 1+1/50) (hc : 1-theta ≤ c) (hc' : c ≤ 1) (he : 0 ≤ E) :
    let D := N+S-theta*S-c
    let F := baseline (c+2) (N+S+2) - theta^2*((N+2)*S)
    (F ≤ C*E → D ≤ 5*|C| * E) ∧ (D ≤ C*E → F ≤ 2*|C| * E) := by
  intro D F
  let k := c+2*theta - S - (1-theta)*N
  have heq : F = D*k := by unfold F D k baseline; ring
  have ht : 1/4 ≤ theta := by
    unfold theta
    nlinarith [sqrt_nonneg 2,sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
  have hk : 1/5 ≤ k := by unfold k; linarith [mul_nonneg theta_range.1.le hn]
  have hk' : k ≤ 2 := by
    unfold k
    linarith [mul_nonneg (show 0 ≤ 1-theta by linarith [theta_range.2]) hn,theta_range.2]
  have hC := mul_le_mul_of_nonneg_right (le_abs_self C) he
  constructor
  · intro hf
    by_cases hd : D ≤ 0
    · exact hd.trans (by positivity)
    linarith [mul_le_mul_of_nonneg_left hk (le_of_not_ge hd)]
  · intro hd
    rw [heq]
    exact (mul_le_mul (hd.trans hC) hk' (by linarith) (by positivity)).trans (by linarith)

variable (K : Type) [Field K] [NumberField K]

def lossAt (L : H) (x : ℝ) (u v : Vec) (P : Finset Nat.Primes) (a : Nat.Primes → ℝ) :=
  baseline (center K+2) (total P a+2) - theta^2 *
    anchored (total P a) u v (taggedSum K L x u v P a)

theorem anchor_window (L : H) (x : ℝ) {u v : Vec} (huv : square u = square v)
    (hne : u ≠ v) {δ T : ℝ} (hd : 0 < δ) (hδ : δ ≤ 1/16)
    (ht : 10000 ≤ δ^2/10^12*T) {i : ℕ} (hi : (i:ℝ)/T ≤ δ*T)
    {P : Finset Nat.Primes} (hs : support δ T i P) (C : ℝ) :
    let a := term δ T i
    let D := discrepancy K P a
    let F := lossAt K L x u v P a
    let E := tolerance δ T
    (F ≤ C*E → D ≤ 5*|C| * E) ∧ (D ≤ C*E → F ≤ 2*|C| * E) := by
  intro a D F E
  obtain ⟨hn,hS,ha⟩ := window_bounds K hd hδ ht hi hs
  have hc : 1-theta ≤ center K := by
    have hg : (1:ℝ) ≤ Module.finrank ℚ K := by exact_mod_cast Module.finrank_pos (R:=ℚ) (M:=K)
    exact sub_le_sub_left (div_le_self theta_range.1.le hg) _
  have he : D = nonsplit K P a + splitMass K P a - theta*splitMass K P a - center K := by
    unfold D discrepancy center
    rw [← partition K P a]
    ring
  unfold F lossAt
  rw [he,resolve,← partition K P a,add_comm (splitMass K P a),shift_product _ _ huv hne]
  exact anchored_cost (C := C) hn hS ha hc (center_range K).2 (exp_pos _).le

def AnchoredTest (L : H) (x : ℝ) (u v : Vec) : Prop :=
  ∃ᶠ δ : ℝ in 𝓝[>] (0:ℝ), ∃ C : ℝ, ∃ᶠ T : ℝ in atTop,
    ∀ i : ℕ, (i:ℝ)/T ≤ δ*T →
    ∃ P : Finset Nat.Primes, support δ T i P ∧
      lossAt K L x u v P (term δ T i) ≤ C * tolerance δ T

theorem anchored_iff (L : H) (x : ℝ) {u v : Vec} (huv : square u = square v)
    (hne : u ≠ v) : AnchoredTest K L x u v ↔ LiuPrime.Test K := by
  rw [← LiuDifference.iff_test]
  have near : ∀ᶠ δ : ℝ in 𝓝[>] (0:ℝ), 0 < δ ∧ δ < 1/16 :=
    Ioo_mem_nhdsGT (by norm_num : (0:ℝ) < 1/16)
  have late (δ : ℝ) (hd : 0 < δ) : ∀ᶠ T : ℝ in atTop, 10000 ≤ δ^2/10^12*T := by
    filter_upwards [eventually_ge_atTop (10000 / (δ^2/10^12))] with T ht
    rw [mul_comm]
    exact (div_le_iff₀ (by positivity)).mp ht
  constructor
  · intro h
    apply (h.and_eventually near).mono
    rintro δ ⟨⟨C,hC⟩,hd,hδ⟩
    refine ⟨5*|C|,(hC.and_eventually (late δ hd)).mono ?_⟩
    rintro T ⟨h,ht⟩ i hi
    obtain ⟨P,hp,hm⟩ := h i hi
    exact ⟨P,hp,(anchor_window K L x huv hne hd hδ.le ht hi hp C).1 hm⟩
  · intro h
    apply (h.and_eventually near).mono
    rintro δ ⟨⟨C,hC⟩,hd,hδ⟩
    refine ⟨2*|C|,(hC.and_eventually (late δ hd)).mono ?_⟩
    rintro T ⟨h,ht⟩ i hi
    obtain ⟨P,hp,hm⟩ := h i hi
    exact ⟨P,hp,(anchor_window K L x huv hne hd hδ.le ht hi hp C).2 hm⟩


theorem separation {A S T : ℝ} (ha : A ≤ 1+1/50) (hs : 0 ≤ S) (hs' : S ≤ A)
    (ht : 0 ≤ T) (ht' : T ≤ A) :
    49/50 * |S-T| ≤ |(A-S+2)*S - (A-T+2)*T| ∧
    |(A-S+2)*S - (A-T+2)*T| ≤ 151/50 * |S-T| := by
  have lo : 49/50 ≤ A+2-S-T := by linarith
  have hi : A+2-S-T ≤ 151/50 := by linarith
  rw [show (A-S+2)*S - (A-T+2)*T = (A+2-S-T)*(S-T) by ring,
    abs_mul,abs_of_nonneg (by linarith : 0 ≤ A+2-S-T)]
  exact ⟨mul_le_mul_of_nonneg_right lo (abs_nonneg _),mul_le_mul_of_nonneg_right hi (abs_nonneg _)⟩

theorem single_length {u v : Vec} (huv : square u = square v) (hne : u ≠ v)
    {A S T : ℝ} (ha : A ≤ 1+1/50) (hs : 0 ≤ S) (hs' : S ≤ A)
    (ht : 0 ≤ T) (ht' : T ≤ A) :
    square ((A-S) • u + S • v + (2:ℝ) • u) =
      square ((A-T) • u + T • v + (2:ℝ) • u) ↔ S = T := by
  refine ⟨fun h => ?_,fun e => by rw [e]⟩
  have he := shift_product (A-S) S huv hne
  have he' := shift_product (A-T) T huv hne
  rw [sub_add_cancel,anchored,h] at he
  rw [sub_add_cancel,anchored] at he'
  have hx := (separation ha hs hs' ht ht').1
  rw [he.symm.trans he',sub_self,abs_zero] at hx
  exact sub_eq_zero.mp (abs_eq_zero.mp (by linarith [abs_nonneg (S-T)]))

end FieldTarget.RingPaint
end
#print axioms FieldTarget.RingPaint.shift_product
#print axioms FieldTarget.RingPaint.anchored_iff
#print axioms FieldTarget.RingPaint.single_length
