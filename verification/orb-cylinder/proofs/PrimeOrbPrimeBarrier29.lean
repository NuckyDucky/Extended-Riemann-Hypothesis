import LiuAveragePhase
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Algebra.Order.Floor.Semifield
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The simultaneous transport of signed carry changes.
The common-denominator statement takes an explicit finite candidate set.
It uses no assumption about the asymptotic distribution of primes. -/

noncomputable section
namespace FieldTarget.PrimeBarrier
open Finset
open scoped Classical
set_option maxHeartbeats 640000

def bit (t : ℝ) : ℝ := ((⌊t⌋₊ % 2 : ℕ) : ℝ)

theorem bit_eq_carry (p n : ℕ) :
    bit ((2*n:ℕ) / (p:ℝ)) = LiuAverage.carry p n := by
  rw [bit, Nat.floor_div_eq_div, LiuAverage.carry]

def Bad (x y : ℝ) (p : Nat.Primes) :=
  ∃ k : ℕ, (p.val:ℝ)*x < k ∧ (k:ℝ) ≤ p.val*y ∧ ¬p.val ∣ k

theorem unique_bad {x y : ℝ} (p q : Nat.Primes)
    (short : (p.val:ℝ) * q.val * (y-x) < 1)
    (hp : Bad x y p) (hq : Bad x y q) : p = q := by
  obtain ⟨a,ha,ha',nda⟩ := hp
  obtain ⟨b,hb,hb',_⟩ := hq
  have pp : (0:ℝ) < p.val := by exact_mod_cast p.property.pos
  have pq : (0:ℝ) < q.val := by exact_mod_cast q.property.pos
  have le : a*q.val < b*p.val+1 := by
    have h : (a:ℝ)*q.val < b*p.val+1 := by
      linarith only [short, mul_le_mul_of_nonneg_right ha' pq.le, mul_lt_mul_of_pos_right hb pp]
    exact_mod_cast h
  have ge : b*p.val < a*q.val+1 := by
    have h : (b:ℝ)*p.val < a*q.val+1 := by
      linarith only [short, mul_le_mul_of_nonneg_right hb' pp.le, mul_lt_mul_of_pos_right ha pq]
    exact_mod_cast h
  have hdiv : p.val ∣ a*q.val := by
    rw [show a*q.val = b*p.val by omega]
    exact dvd_mul_left _ _
  exact Subtype.ext ((Nat.prime_dvd_prime_iff_eq p.property q.property).mp
    ((p.property.dvd_mul.mp hdiv).resolve_left nda))

private theorem parity_jump {a n : ℕ} (hn : n%2 = 1) (hd : n ∣ a+1) :
    (a+1)%2 = ((a+1)/n)%2 ∧ a%2 = (a/n)%2 := by
  obtain ⟨b,hb⟩ := hd
  have pn : 0 < n := by omega
  have pb : 0 < b := by
    by_contra! h
    rw [show b = 0 by omega, mul_zero] at hb
    omega
  have h1 : (a+1)/n = b := by rw [hb, Nat.mul_div_cancel_left _ pn]
  have h2 : a/n = b-1 := by
    apply Nat.div_eq_of_lt_le
    · have e := Nat.mul_add n (b-1) 1
      rw [Nat.sub_add_cancel pb, Nat.mul_one] at e
      rw [Nat.mul_comm]
      omega
    · rw [Nat.sub_add_cancel pb, Nat.mul_comm]
      omega
  have h3 : (a+1)%2 = b%2 := by
    rw [hb, Nat.mul_mod, hn, one_mul, Nat.mod_mod]
  omega

theorem one_transport {x y : ℝ} (hx : 0 ≤ x) (hy : x ≤ y) (p : Nat.Primes)
    (ho : p.val % 2 = 1) (short : (p.val:ℝ) * (y-x) < 1)
    (good : ¬Bad x y p) :
    bit y - bit x = bit (p.val*y) - bit (p.val*x) := by
  have pp : (0:ℝ) < p.val := by exact_mod_cast p.property.pos
  have hf (z : ℝ) : ⌊z⌋₊ = ⌊(p.val:ℝ)*z⌋₊ / p.val := by
    rw [← Nat.floor_div_natCast, mul_div_cancel_left₀ _ pp.ne']
  have hl := Nat.floor_mono (mul_le_mul_of_nonneg_left hy pp.le)
  have hu := Nat.floor_le (mul_nonneg pp.le (hx.trans hy))
  have ha := Nat.lt_floor_add_one ((p.val:ℝ)*x)
  have hs : ⌊(p.val:ℝ)*y⌋₊ < ⌊(p.val:ℝ)*x⌋₊ + 2 := by
    have h : (⌊(p.val:ℝ)*y⌋₊:ℝ) < (⌊(p.val:ℝ)*x⌋₊:ℝ) + 2 := by linarith
    exact_mod_cast h
  unfold bit
  rw [hf x, hf y]
  by_cases he : ⌊(p.val:ℝ)*y⌋₊ = ⌊(p.val:ℝ)*x⌋₊
  · rw [he, sub_self, sub_self]
  have e : ⌊(p.val:ℝ)*y⌋₊ = ⌊(p.val:ℝ)*x⌋₊+1 := by omega
  have hd : p.val ∣ ⌊(p.val:ℝ)*x⌋₊+1 := by
    by_contra h
    refine good ⟨_, ?_, ?_, h⟩
    · simpa only [Nat.cast_add, Nat.cast_one] using ha
    · rwa [e] at hu
  obtain ⟨h1,h2⟩ := parity_jump ho hd
  rw [e, ← h1, ← h2]

variable {J : Type*} [Fintype J]

theorem simultaneous (x y : J → ℝ) (hx : ∀ j, 0 ≤ x j) (hy : ∀ j, x j ≤ y j)
    (P : Finset Nat.Primes) (ho : ∀ p ∈ P, p.val % 2 = 1)
    (hc : Fintype.card J < P.card)
    (hshort : ∀ j, ∀ p ∈ P, ∀ q ∈ P, (p.val:ℝ)*q.val*(y j-x j) < 1) :
    ∃ p ∈ P, ∀ j, bit (y j) - bit (x j) =
      bit ((p.val:ℝ)*y j) - bit ((p.val:ℝ)*x j) := by
  let bad := fun j => P.filter (Bad (x j) (y j))
  have hbad (j : J) : (bad j).card ≤ 1 := by
    refine card_le_one.mpr fun p hp q hq => ?_
    obtain ⟨hP, h⟩ := mem_filter.mp hp
    obtain ⟨hQ, g⟩ := mem_filter.mp hq
    exact unique_bad p q (hshort j p hP q hQ) h g
  have hcount : (univ.biUnion bad).card ≤ Fintype.card J := by
    refine card_biUnion_le.trans ?_
    simpa using sum_le_sum (s := univ) (fun j _ => hbad j)
  obtain ⟨p, hp, hn⟩ := not_subset.mp
    (show ¬ P ⊆ univ.biUnion bad from fun h => (not_lt.mpr
      ((card_le_card h).trans hcount)) hc)
  refine ⟨p,hp,fun j => one_transport (hx j) (hy j) p (ho p hp) ?_ ?_⟩
  · have ph : (1:ℝ) ≤ p.val := by exact_mod_cast p.property.one_lt.le
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right
      (le_mul_of_one_le_right (by positivity) ph) (sub_nonneg.mpr (hy j)))
        (hshort j p hp p hp)
  · exact fun h => hn (mem_biUnion.mpr ⟨j,mem_univ _,mem_filter.mpr ⟨hp,h⟩⟩)

end FieldTarget.PrimeBarrier
end
#print axioms FieldTarget.PrimeBarrier.bit_eq_carry
#print axioms FieldTarget.PrimeBarrier.unique_bad
#print axioms FieldTarget.PrimeBarrier.one_transport
#print axioms FieldTarget.PrimeBarrier.simultaneous

/-! Finite positive-mass cells. The rows and labels may be signed.
The mass hypotheses are isolated from the analytic prime-count input. -/

noncomputable section
namespace FieldTarget.PrimeBarrier
open Finset
open scoped Classical
set_option maxHeartbeats 750000

variable {P C J : Type*} [Fintype P] [Fintype C]

/-- The transcript produced by the constant half-label assignment. -/
def middle (a : P → ℝ) (v : P → J → ℝ) (j : J) : ℝ :=
  ∑ p, a p * (1/2) * v p j

def obs (a : P → ℝ) (v : P → J → ℝ) (z : P → ℝ) (j : J) : ℝ :=
  ∑ p, a p * z p * v p j

def target (a err z : P → ℝ) : ℝ :=
  ∑ p, a p * z p * (1 - err p) / 2

theorem distribute (a : P → ℝ) (ha : ∀ p, 0 ≤ a p)
    (v : P → J → ℝ) (V : C → J → ℝ)
    (b : C → ℝ) (hb : ∀ c, |b c| = 1) (ht : ∑ c, b c = 1)
    (hv : ∀ j, ∑ c, b c * V c j = 0)
    (w : C → P → ℝ) (hw : ∀ c p, 0 ≤ w c p)
    (hs : ∀ c p, w c p ≠ 0 → ∀ j, v p j = V c j)
    (cap : ∀ p, ∑ c, w c p ≤ 1) {D : ℝ}
    (mass : ∀ c, ∑ p, a p * w c p = D) :
    ∃ u : P → ℝ, (∀ p, |u p| ≤ 1) ∧ (∀ j, obs a v u j = 0) ∧
      (∑ p, a p * u p) = D ∧ ∑ p, |a p * u p| ≤ Fintype.card C * D := by
  let u := fun p => ∑ c, b c * w c p
  have bound (p : P) : |u p| ≤ ∑ c, w c p := by
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun c _ => ?_)
    rw [abs_mul, hb c, abs_of_nonneg (hw c p), one_mul]
  refine ⟨u, fun p => (bound p).trans (cap p), ?_, ?_, ?_⟩
  · intro j
    unfold obs u
    simp_rw [Finset.mul_sum, Finset.sum_mul]
    rw [sum_comm]
    calc
      _ = ∑ c, (b c * V c j) * D := by
        refine sum_congr rfl fun c _ => ?_
        rw [← mass c, Finset.mul_sum]
        refine sum_congr rfl fun p _ => ?_
        by_cases h : w c p = 0
        · simp [h]
        · rw [hs c p h j]
          ring
      _ = 0 := by rw [← Finset.sum_mul, hv j, zero_mul]
  · unfold u
    simp_rw [Finset.mul_sum]
    rw [sum_comm]
    calc
      _ = ∑ c, b c * D := by
        refine sum_congr rfl fun c _ => ?_
        rw [← mass c, Finset.mul_sum]
        exact sum_congr rfl fun p _ => mul_left_comm _ _ _
      _ = D := by rw [← Finset.sum_mul, ht, one_mul]
  · calc
      _ ≤ ∑ p, a p * ∑ c, w c p := by
        refine sum_le_sum fun p _ => ?_
        rw [abs_mul, abs_of_nonneg (ha p)]
        exact mul_le_mul_of_nonneg_left (bound p) (ha p)
      _ = _ := by
        simp_rw [Finset.mul_sum]
        rw [sum_comm]
        simp [mass, nsmul_eq_mul]

theorem gap (a : P → ℝ) (v : P → J → ℝ) (err : P → ℝ) (u : P → ℝ)
    (hu : ∀ p, |u p| ≤ 1) (hv : ∀ j, obs a v u j = 0)
    {D A e : ℝ} (ht : ∑ p, a p * u p = D)
    (hb : ∑ p, |a p * u p| ≤ A) (he : ∀ p, |err p| ≤ e)
    (he0 : 0 ≤ e) (hc : 2 * A * e ≤ D) :
    ∃ z z' : P → ℝ, (∀ p, z p ∈ Set.Icc 0 1 ∧ z' p ∈ Set.Icc 0 1) ∧
      (∀ j, obs a v z j = middle a v j ∧ obs a v z' j = middle a v j) ∧
      D/4 ≤ target a err z - target a err z' := by
  let z := fun p => (1 + u p)/2
  let z' := fun p => (1 - u p)/2
  refine ⟨z,z',?_,?_,?_⟩
  · intro p
    have h := abs_le.mp (hu p)
    unfold z z'
    simp only [Set.mem_Icc]
    constructor <;> constructor <;> linarith
  · intro j
    constructor
    · calc
        _ = middle a v j + obs a v u j / 2 := by
          rw [obs, middle, obs, Finset.sum_div, ← sum_add_distrib]
          refine sum_congr rfl fun p _ => ?_
          unfold z
          ring
        _ = _ := by rw [hv j]; ring
    · calc
        _ = middle a v j - obs a v u j / 2 := by
          rw [obs, middle, obs, Finset.sum_div, ← sum_sub_distrib]
          refine sum_congr rfl fun p _ => ?_
          unfold z'
          ring
        _ = _ := by rw [hv j]; ring
  · have bad : (∑ p, a p * u p * err p) ≤ A * e := by
      refine le_trans (le_abs_self _) ((abs_sum_le_sum_abs _ _).trans ?_)
      refine le_trans ?_ (mul_le_mul_of_nonneg_right hb he0)
      rw [Finset.sum_mul]
      refine sum_le_sum fun p _ => ?_
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left (he p) (abs_nonneg _)
    calc
      _ ≤ (D - ∑ p, a p * u p * err p) / 2 := by linarith
      _ = _ := by
        rw [← ht, ← sum_sub_distrib, Finset.sum_div, target, target, ← sum_sub_distrib]
        refine sum_congr rfl fun p _ => ?_
        unfold z z'
        ring

/-- The lower bound supplied by the prime cells is the only size input.
No disjointness assumption is imposed on the cells. -/
theorem positive_cells (a : P → ℝ) (ha : ∀ p, 0 ≤ a p)
    (v : P → J → ℝ) (V : C → J → ℝ)
    (b : C → ℝ) (hb : ∀ c, |b c| = 1) (ht : ∑ c, b c = 1)
    (hv : ∀ j, ∑ c, b c * V c j = 0)
    (cell : C → Finset P) (hs : ∀ c, ∀ p ∈ cell c, ∀ j, v p j = V c j)
    {D e : ℝ} (hd : 0 < D)
    (mass : ∀ c, Fintype.card C * D ≤ ∑ p ∈ cell c, a p)
    (err : P → ℝ) (he : ∀ p, |err p| ≤ e) (he0 : 0 ≤ e)
    (hc : 2 * (Fintype.card C : ℝ) * e ≤ 1) :
    ∃ z z' : P → ℝ, (∀ p, z p ∈ Set.Icc 0 1 ∧ z' p ∈ Set.Icc 0 1) ∧
      (∀ j, obs a v z j = middle a v j ∧ obs a v z' j = middle a v j) ∧
      D/4 ≤ target a err z - target a err z' := by
  have hn : 0 < Fintype.card C := by
    by_contra! h
    have h0 : (univ : Finset C) = ∅ := card_eq_zero.mp (by rw [card_univ]; omega)
    rw [h0, sum_empty] at ht
    norm_num at ht
  let M := fun c => ∑ p ∈ cell c, a p
  have hm (c : C) : 0 < M c := lt_of_lt_of_le (by positivity) (mass c)
  let w := fun c p => if p ∈ cell c then D / M c else 0
  have hw (c : C) (p : P) : 0 ≤ w c p := by
    unfold w
    split
    · exact div_nonneg hd.le (hm c).le
    · exact le_rfl
  have hv' (c : C) (p : P) (h : w c p ≠ 0) : ∀ j, v p j = V c j := by
    apply hs c p
    by_contra he'
    exact h (ite_eq_right he')
  have cap (p : P) : ∑ c, w c p ≤ 1 := by
    have hp : (0:ℝ) < Fintype.card C := by exact_mod_cast hn
    calc
      _ ≤ ∑ _c : C, (1:ℝ)/Fintype.card C := by
        refine sum_le_sum fun c _ => ?_
        unfold w
        split
        · rw [div_le_div_iff₀ (hm c) hp, one_mul, mul_comm D]
          exact mass c
        · positivity
      _ = 1 := by rw [sum_const, card_univ, nsmul_eq_mul, ← mul_div_assoc,
        mul_one, div_self hp.ne']
  have wm (c : C) : ∑ p, a p * w c p = D := by
    have h : univ.filter (fun p => p ∈ cell c) = cell c := by ext; simp
    simp only [w, mul_ite, mul_zero]
    rw [← sum_filter, h, ← Finset.sum_mul]
    change M c * (D / M c) = D
    exact mul_div_cancel₀ _ (hm c).ne'
  obtain ⟨u, hu, hu', hsum, hvar⟩ := distribute a ha v V b hb ht hv w hw hv' cap wm
  apply gap a v err u hu hu' hsum hvar he he0
  nlinarith [mul_le_mul_of_nonneg_right hc hd.le]

end FieldTarget.PrimeBarrier
end
#print axioms FieldTarget.PrimeBarrier.distribute
#print axioms FieldTarget.PrimeBarrier.gap
#print axioms FieldTarget.PrimeBarrier.positive_cells

/-! Deterministic rounding with a finite list of simultaneous real constraints. -/
noncomputable section
namespace FieldTarget.PrimeBarrier
open Finset
open scoped Classical
set_option maxHeartbeats 800000

variable {P J : Type*} [Fintype P] [Fintype J]

def frac (x : P → ℝ) := univ.filter (fun p => 0 < x p ∧ x p < 1)

private theorem line (x : P → ℝ) (v : P → J → ℝ)
    (h : Fintype.card J < (frac x).card) :
    ∃ d : P → ℝ, (∀ p, p ∉ frac x → d p = 0) ∧ (∃ p, d p ≠ 0) ∧
      ∀ j, ∑ p, d p * v p j = 0 := by
  have hi : ¬LinearIndependent ℝ (fun p : ↥(frac x) => v p.val) := by
    intro g
    have b := g.fintype_card_le_finrank
    rw [Fintype.card_coe, Module.finrank_pi] at b
    omega
  obtain ⟨u,hu,p,hp⟩ := Fintype.not_linearIndependent_iff.mp hi
  let d := fun q => if hq : q ∈ frac x then u ⟨q,hq⟩ else 0
  have off (q) (hq : q ∉ frac x) : d q = 0 := by simp [d,hq]
  refine ⟨d,off,⟨p.val,by simpa [d,p.property] using hp⟩,fun j => ?_⟩
  have hh := congrFun hu j
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hh
  rw [← sum_subset (subset_univ (frac x))
    (show ∀ q ∈ (univ : Finset P), q ∉ frac x → d q * v q j = 0 from
      fun q _ hq => by rw [off q hq, zero_mul])]
  rw [← Finset.sum_finset_coe]
  simpa [d] using hh

private def stepSize (x d : ℝ) := if 0 < d then (1-x)/d else (-x)/d

private theorem first_face {x d : ℝ} (hx : 0 < x ∧ x < 1) (hd : d ≠ 0) :
    0 < stepSize x d ∧ (x + stepSize x d*d = 0 ∨ x + stepSize x d*d = 1) := by
  unfold stepSize
  split
  next h =>
    rw [div_mul_cancel₀ _ hd]
    exact ⟨div_pos (by linarith) h, Or.inr (by ring)⟩
  next h =>
    rw [div_mul_cancel₀ _ hd]
    exact ⟨div_pos_of_neg_of_neg (by linarith) (lt_of_le_of_ne (not_lt.mp h) hd), Or.inl (by ring)⟩

private theorem within {x d t : ℝ} (hx : 0 < x ∧ x < 1) (hd : d ≠ 0)
    (ht : 0 ≤ t) (hh : t ≤ stepSize x d) :
    x + t*d ∈ Set.Icc (0:ℝ) 1 := by
  unfold stepSize at hh
  split at hh
  next h =>
    have := (le_div_iff₀ h).mp hh
    exact ⟨by nlinarith, by linarith⟩
  next h =>
    have hn : d < 0 := lt_of_le_of_ne (not_lt.mp h) hd
    have := (le_div_iff_of_neg hn).mp hh
    exact ⟨by linarith, by nlinarith⟩

theorem to_faces (v : P → J → ℝ) (x : P → ℝ) (hx : ∀ p, x p ∈ Set.Icc 0 1) :
    ∃ y : P → ℝ, (∀ p, y p ∈ Set.Icc 0 1) ∧ (frac y).card ≤ Fintype.card J ∧
      ∀ j, (∑ p, y p * v p j) = ∑ p, x p * v p j := by
  by_cases h : (frac x).card ≤ Fintype.card J
  · exact ⟨x,hx,h,fun j => rfl⟩
  obtain ⟨d,off,⟨q,hq⟩,zero⟩ := line x v (lt_of_not_ge h)
  have hin (p : P) (hp : d p ≠ 0) : p ∈ frac x := by
    by_contra hn
    exact hp (off p hn)
  have interior (p : P) (hp : d p ≠ 0) : 0 < x p ∧ x p < 1 :=
    (mem_filter.mp (hin p hp)).2
  let S := univ.filter (fun p => d p ≠ 0)
  obtain ⟨b,hb,hm⟩ := exists_min_image S (fun p => stepSize (x p) (d p))
    ⟨q,mem_filter.mpr ⟨mem_univ _,hq⟩⟩
  have hb' := (mem_filter.mp hb).2
  obtain ⟨ht,hit⟩ := first_face (interior b hb') hb'
  let t := stepSize (x b) (d b)
  let z := fun p => x p + t*d p
  have hz (p) : z p ∈ Set.Icc (0:ℝ) 1 := by
    by_cases hp : d p = 0
    · simpa [z,hp] using hx p
    exact within (interior p hp) hp ht.le (hm p (mem_filter.mpr ⟨mem_univ _,hp⟩))
  have hlt : (frac z).card < (frac x).card := by
    apply card_lt_card
    constructor
    · intro p hp
      by_contra hn
      have hu := (mem_filter.mp hp).2
      simp only [z,off p hn,mul_zero,add_zero] at hu
      exact hn (mem_filter.mpr ⟨mem_univ _,hu⟩)
    · intro hsub
      have hi := (mem_filter.mp (hsub (hin b hb'))).2
      change z b = 0 ∨ z b = 1 at hit
      rcases hit with h0|h1 <;> linarith
  obtain ⟨y,hy,card,eq⟩ := to_faces v z hz
  refine ⟨y,hy,card,fun j => ?_⟩
  rw [eq j]
  unfold z
  simp_rw [add_mul,mul_assoc t]
  rw [sum_add_distrib,← Finset.mul_sum,zero j,mul_zero,add_zero]
termination_by (frac x).card

theorem binary_round (v : P → J → ℝ) (x : P → ℝ) (hx : ∀ p, x p ∈ Set.Icc 0 1)
    {B : ℝ} (hb : 0 ≤ B) (hv : ∀ p j, |v p j| ≤ B) :
    ∃ z : P → ℝ, (∀ p, z p = 0 ∨ z p = 1) ∧
      ∀ j, |(∑ p, z p * v p j) - ∑ p, x p * v p j| ≤ Fintype.card J * B := by
  obtain ⟨y,hy,hc,he⟩ := to_faces v x hx
  let z := fun p => if y p = 1 then (1:ℝ) else 0
  refine ⟨z,fun p => by unfold z; split <;> simp, fun j => ?_⟩
  rw [← he j, ← sum_sub_distrib]
  have h (p) (hp : p ∉ frac y) : z p = y p := by
    have ha := hy p
    simp only [frac,mem_filter,mem_univ,true_and] at hp
    unfold z
    split
    next eq => exact eq.symm
    next hn =>
      have hl := ha.1
      have hr := ha.2
      by_contra h0
      exact hp ⟨lt_of_le_of_ne hl h0,lt_of_le_of_ne hr hn⟩
  rw [← sum_subset (subset_univ (frac y))
    (show ∀ p ∈ (univ : Finset P), p ∉ frac y → z p*v p j - y p*v p j = 0 from
      fun p _ hp => by rw [h p hp,sub_self])]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ _p ∈ frac y, B := by
      refine sum_le_sum fun p hp => ?_
      have hu := (mem_filter.mp hp).2
      have eq : z p = 0 := ite_eq_right hu.2.ne
      rw [eq,zero_mul,zero_sub,abs_neg,abs_mul,abs_of_pos hu.1]
      exact (mul_le_of_le_one_left (abs_nonneg _) hu.2.le).trans (hv p j)
    _ ≤ _ := by
      rw [sum_const,nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast hc) hb

end FieldTarget.PrimeBarrier
end
#print axioms FieldTarget.PrimeBarrier.to_faces
#print axioms FieldTarget.PrimeBarrier.binary_round
