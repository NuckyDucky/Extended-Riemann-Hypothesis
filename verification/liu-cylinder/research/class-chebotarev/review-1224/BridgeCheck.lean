import Mathlib
import OAI.NumberTheory.Transcendence.Tensor.Tropical.Separation

/-!
# A tropical comparison principle, proved independently

Setting: a commutative monoid with a join over which multiplication distributes, and a
compatible preorder `R` with a power unit `u`. If every tropical price `v` (monotone,
`v (x*y) = v x + v y`, `v (x ⊔ y) = max`) has `v x ≤ v y`, then `x ≤ y` holds after
amortization: `R (x^(m*j)) (y^(m*j) * u^j)` for some `j > 0`.

The argument is the classical one (Strassen's spectral theorem, 1988; Fritz's abstract
Vergleichsstellensätze):
1. pass to the catalytic preorder;
2. use Zorn's lemma to extend it to a total cancellative preorder avoiding the target;
3. read off a real price by Archimedean cuts against the power unit;
4. separate.

It replaces the role of OpenAI's `Tensor/Tropical/Separation.lean` in the price chain.
It was written from the classical argument, not from that file.
-/

namespace ClassChebotarev.Tropical

/-- Multiplication distributes over the join. -/
class SupMul (A : Type*) [CommMonoid A] [SemilatticeSup A] : Prop where
  sup_mul : ∀ a b c : A, (a ⊔ b) * c = a * c ⊔ b * c

variable {A : Type*} [CommMonoid A] [SemilatticeSup A]

/-- A compatible preorder: contains the join order, transitive, multiplicative, closed under
joins on the left, with `1` at the bottom. -/
structure Compat (R : A → A → Prop) : Prop where
  of_le : ∀ {x y : A}, x ≤ y → R x y
  trans : ∀ {x y z : A}, R x y → R y z → R x z
  mul : ∀ {x y : A} (z : A), R x y → R (x * z) (y * z)
  sup : ∀ {x y z : A}, R x z → R y z → R (x ⊔ y) z
  one : ∀ x : A, R 1 x

/-- A tropical price. -/
structure IsPrice (R : A → A → Prop) (v : A → ℝ) : Prop where
  mono : ∀ {x y : A}, R x y → v x ≤ v y
  mul : ∀ x y : A, v (x * y) = v x + v y
  sup : ∀ x y : A, v (x ⊔ y) = max (v x) (v y)

/-- Every element lies below some power of `u`. -/
def PowerUnit (R : A → A → Prop) (u : A) : Prop := ∀ x, ∃ n : ℕ, R x (u ^ n)

/-- Cancellation. -/
def Cancel (R : A → A → Prop) : Prop := ∀ {x y : A} (c : A), R (x * c) (y * c) → R x y

/-- The catalytic preorder. -/
def Cat (R : A → A → Prop) (x y : A) : Prop := ∃ c, R (x * c) (y * c)

/-! ### Monotonicity in the join order -/

section Order
variable [SupMul A]

theorem mul_le_mul_of_le {x y : A} (z : A) (h : x ≤ y) : x * z ≤ y * z := by
  have : y * z = x * z ⊔ y * z := by rw [← SupMul.sup_mul, sup_eq_right.mpr h]
  rw [this]; exact le_sup_left

theorem mul_le_mul' {x y a b : A} (h : x ≤ a) (g : y ≤ b) : x * y ≤ a * b :=
  (mul_le_mul_of_le y h).trans (by rw [mul_comm a y, mul_comm a b]; exact mul_le_mul_of_le a g)

theorem pow_le_pow_of_le {x y : A} (h : x ≤ y) (n : ℕ) : x ^ n ≤ y ^ n := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ, pow_succ]; exact mul_le_mul' ih h

theorem mul_sup' (a b c : A) : c * (a ⊔ b) = c * a ⊔ c * b := by
  rw [mul_comm, SupMul.sup_mul, mul_comm a, mul_comm b]

theorem mul_le_mul_left_of_le {x y : A} (z : A) (h : x ≤ y) : z * x ≤ z * y := by
  rw [mul_comm z x, mul_comm z y]; exact mul_le_mul_of_le z h

/-- **The binomial inequality.** With `s = a ⊔ b`:
`s^(p+q) ≤ a^p * s^q ⊔ b^q * s^p`. -/
theorem binomial (a b : A) : ∀ n p q : ℕ, p + q = n →
    (a ⊔ b) ^ n ≤ a ^ p * (a ⊔ b) ^ q ⊔ b ^ q * (a ⊔ b) ^ p := by
  intro n
  induction n with
  | zero =>
    intro p q h
    obtain ⟨rfl, rfl⟩ : p = 0 ∧ q = 0 := by omega
    simp
  | succ n ih =>
    intro p q h
    have ha : a ≤ a ⊔ b := le_sup_left
    have hb : b ≤ a ⊔ b := le_sup_right
    rcases Nat.eq_zero_or_pos p with rfl | hp
    · simp only [pow_zero, one_mul, zero_add] at h ⊢
      rw [h]; exact le_sup_left
    obtain ⟨p, rfl⟩ : ∃ p', p = p' + 1 := ⟨p - 1, by omega⟩
    have hsplit : (a ⊔ b) ^ (n + 1) = (a ⊔ b) ^ n * a ⊔ (a ⊔ b) ^ n * b := by
      rw [pow_succ, mul_sup']
    rw [hsplit]
    apply sup_le
    · have h2 := mul_le_mul_of_le a (ih p q (by omega))
      rw [SupMul.sup_mul] at h2
      refine h2.trans (sup_le_sup (le_of_eq (by rw [pow_succ]; ac_rfl)) ?_)
      calc b ^ q * (a ⊔ b) ^ p * a = b ^ q * ((a ⊔ b) ^ p * a) := by ac_rfl
        _ ≤ b ^ q * ((a ⊔ b) ^ p * (a ⊔ b)) := mul_le_mul_left_of_le _ (mul_le_mul_left_of_le _ ha)
        _ = b ^ q * (a ⊔ b) ^ (p + 1) := by rw [pow_succ]
    · rcases Nat.eq_zero_or_pos q with rfl | hq
      · have hn : n = p := by omega
        rw [hn]
        calc (a ⊔ b) ^ p * b ≤ (a ⊔ b) ^ p * (a ⊔ b) := mul_le_mul_left_of_le _ hb
          _ = 1 * (a ⊔ b) ^ (p + 1) := by rw [pow_succ, one_mul]
          _ ≤ a ^ (p + 1) * (a ⊔ b) ^ 0 ⊔ b ^ 0 * (a ⊔ b) ^ (p + 1) := by
              simp only [pow_zero]; exact le_sup_right
      · obtain ⟨q, rfl⟩ : ∃ q', q = q' + 1 := ⟨q - 1, by omega⟩
        have h2 := mul_le_mul_of_le b (ih (p + 1) q (by omega))
        rw [SupMul.sup_mul] at h2
        refine h2.trans (sup_le_sup ?_ (le_of_eq (by rw [pow_succ b q]; ac_rfl)))
        calc a ^ (p + 1) * (a ⊔ b) ^ q * b = a ^ (p + 1) * ((a ⊔ b) ^ q * b) := by ac_rfl
          _ ≤ a ^ (p + 1) * ((a ⊔ b) ^ q * (a ⊔ b)) :=
              mul_le_mul_left_of_le _ (mul_le_mul_left_of_le _ hb)
          _ = a ^ (p + 1) * (a ⊔ b) ^ (q + 1) := by rw [pow_succ (a ⊔ b) q]

theorem binomial_double (a b : A) (N : ℕ) :
    (a ⊔ b) ^ (N + N) ≤ (a ^ N ⊔ b ^ N) * (a ⊔ b) ^ N := by
  have := binomial a b (N + N) N N rfl
  rwa [← SupMul.sup_mul] at this

end Order

/-! ### Elementary facts about compatible preorders -/

namespace Compat
variable {R : A → A → Prop} (hR : Compat R)
include hR

theorem refl (x : A) : R x x := hR.of_le le_rfl

theorem mul_left {x y : A} (z : A) (h : R x y) : R (z * x) (z * y) := by
  rw [mul_comm z x, mul_comm z y]; exact hR.mul z h

theorem mul2 {x y a b : A} (h : R x a) (g : R y b) : R (x * y) (a * b) :=
  hR.trans (hR.mul y h) (hR.mul_left a g)

theorem pow {x y : A} (h : R x y) (n : ℕ) : R (x ^ n) (y ^ n) := by
  induction n with
  | zero => simpa using hR.refl 1
  | succ n ih => rw [pow_succ, pow_succ]; exact hR.mul2 ih h

theorem le_mul (x y : A) : R x (x * y) := by
  have := hR.mul_left x (hR.one y); rwa [mul_one] at this

theorem pow_mono (x : A) {m n : ℕ} (h : m ≤ n) : R (x ^ m) (x ^ n) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
  rw [pow_add]; exact hR.le_mul _ _

end Compat

/-! ### The catalytic preorder is compatible and cancellative -/

theorem Compat.cat [SupMul A] {R : A → A → Prop} (hR : Compat R) : Compat (Cat R) where
  of_le h := ⟨1, hR.of_le (by simpa using h)⟩
  trans := by
    rintro x y z ⟨c, hc⟩ ⟨d, hd⟩
    refine ⟨c * d, ?_⟩
    have h1 := hR.mul d hc
    have h2 := hR.mul c hd
    rw [show y * d * c = y * c * d by ac_rfl, show z * d * c = z * (c * d) by ac_rfl] at h2
    rw [show x * c * d = x * (c * d) by ac_rfl] at h1
    exact hR.trans h1 h2
  mul := by
    rintro x y z ⟨c, hc⟩
    refine ⟨c, ?_⟩
    have := hR.mul z hc
    rwa [show x * c * z = x * z * c by ac_rfl, show y * c * z = y * z * c by ac_rfl] at this
  sup := by
    rintro x y z ⟨c, hc⟩ ⟨d, hd⟩
    refine ⟨c * d, ?_⟩
    rw [SupMul.sup_mul]
    apply hR.sup
    · have := hR.mul d hc
      rwa [mul_assoc, mul_assoc] at this
    · have := hR.mul c hd
      rwa [show y * d * c = y * (c * d) by ac_rfl, show z * d * c = z * (c * d) by ac_rfl] at this
  one x := ⟨1, by simpa using hR.one x⟩

theorem cat_cancel {R : A → A → Prop} : Cancel (Cat R) := by
  rintro x y c ⟨d, hd⟩
  exact ⟨c * d, by rwa [mul_assoc, mul_assoc] at hd⟩

theorem le_cat {R : A → A → Prop} {x y : A} (h : R x y) : Cat R x y := ⟨1, by simpa using h⟩

/-! ### Imposing one comparison, and the Zorn extension -/

section Extension
variable [SupMul A]

/-- Impose `a ≤ b` on `S`. -/
def Impose (S : A → A → Prop) (a b p q : A) : Prop :=
  ∃ n : ℕ, S (p * b ^ n) (q * (a ⊔ b) ^ n)

variable {S : A → A → Prop}

theorem impose_up (hS : Compat S) {a b p q : A} {n : ℕ}
    (h : S (p * b ^ n) (q * (a ⊔ b) ^ n)) (k : ℕ) :
    S (p * b ^ (n + k)) (q * (a ⊔ b) ^ (n + k)) := by
  have h1 := hS.mul (b ^ k) h
  have h2 : q * (a ⊔ b) ^ n * b ^ k ≤ q * (a ⊔ b) ^ (n + k) := by
    rw [pow_add, mul_assoc]
    exact mul_le_mul_left_of_le _ (mul_le_mul_left_of_le _ (pow_le_pow_of_le le_sup_right k))
  have h3 := hS.trans h1 (hS.of_le h2)
  rwa [pow_add, ← mul_assoc]

theorem Compat.impose (hS : Compat S) (a b : A) : Compat (Impose S a b) where
  of_le h := ⟨0, by simpa using hS.of_le h⟩
  trans := by
    rintro p q r ⟨n, h1⟩ ⟨m, h2⟩
    refine ⟨n + m, ?_⟩
    have g1 := hS.mul (b ^ m) h1
    have g2 := hS.mul ((a ⊔ b) ^ n) h2
    rw [show q * (a ⊔ b) ^ n * b ^ m = q * b ^ m * (a ⊔ b) ^ n by ac_rfl] at g1
    have := hS.trans g1 g2
    rw [pow_add, pow_add]
    rwa [show p * b ^ n * b ^ m = p * (b ^ n * b ^ m) by ac_rfl,
      show r * (a ⊔ b) ^ m * (a ⊔ b) ^ n = r * ((a ⊔ b) ^ n * (a ⊔ b) ^ m) by ac_rfl] at this
  mul := by
    rintro p q z ⟨n, h⟩
    refine ⟨n, ?_⟩
    have := hS.mul z h
    rwa [show p * b ^ n * z = p * z * b ^ n by ac_rfl,
      show q * (a ⊔ b) ^ n * z = q * z * (a ⊔ b) ^ n by ac_rfl] at this
  sup := by
    rintro p q r ⟨n, h1⟩ ⟨m, h2⟩
    refine ⟨n + m, ?_⟩
    have g1 := impose_up hS h1 m
    have g2 := impose_up hS h2 n
    rw [add_comm m n] at g2
    rw [SupMul.sup_mul]
    exact hS.sup g1 g2
  one q := ⟨0, by simpa using hS.one q⟩

theorem impose_cancel (hc : Cancel S) (a b : A) : Cancel (Impose S a b) := by
  rintro p q c ⟨n, h⟩
  refine ⟨n, hc c ?_⟩
  rwa [show p * c * b ^ n = p * b ^ n * c by ac_rfl,
    show q * c * (a ⊔ b) ^ n = q * (a ⊔ b) ^ n * c by ac_rfl] at h

theorem le_impose {p q a b : A} (h : S p q) : Impose S a b p q := ⟨0, by simpa using h⟩

theorem impose_self (hS : Compat S) (a b : A) : Impose S a b a b := by
  refine ⟨1, hS.of_le ?_⟩
  simp only [pow_one]
  rw [mul_comm a b]
  exact mul_le_mul_left_of_le b le_sup_left

/-- If imposing either comparison forces `x ≤ y`, then `x ≤ y` already holds. -/
theorem of_both (hS : Compat S) (hc : Cancel S) {a b x y : A}
    (h1 : Impose S a b x y) (h2 : Impose S b a x y) : S x y := by
  obtain ⟨n, g1⟩ := h1
  obtain ⟨m, g2⟩ := h2
  set N := n + m
  have k1 := impose_up hS g1 m
  have k2 := impose_up hS g2 n
  rw [add_comm m n, sup_comm b a] at k2
  have k3 := hS.sup k1 k2
  rw [← mul_sup', sup_comm] at k3
  have k4 := hS.mul ((a ⊔ b) ^ N) k3
  have k5 : x * (a ⊔ b) ^ (N + N) ≤ x * (a ^ N ⊔ b ^ N) * (a ⊔ b) ^ N := by
    rw [mul_assoc]; exact mul_le_mul_left_of_le x (binomial_double a b N)
  have k6 := hS.trans (hS.of_le k5) k4
  rw [mul_assoc y, ← pow_add] at k6
  exact hc _ k6

/-- **Zorn extension.** If `x ≤ y` fails catalytically, there is a total cancellative
compatible preorder containing `R` in which `x ≤ y` still fails. -/
theorem exists_total {R : A → A → Prop} (hR : Compat R) {x y : A} (hxy : ¬ Cat R x y) :
    ∃ T : A → A → Prop, Compat T ∧ Cancel T ∧ (∀ p q, R p q → T p q) ∧ ¬ T x y ∧
      ∀ a b, T a b ∨ T b a := by
  let G : Set (A → A → Prop) := {S | Compat S ∧ Cancel S ∧ ¬ S x y}
  have base : Cat R ∈ G := ⟨hR.cat, cat_cancel, hxy⟩
  obtain ⟨M, hRM, ⟨hM, hMc, hMxy⟩, hmax⟩ := zorn_le_nonempty₀ G (by
    intro c hc hchain t ht
    let U : A → A → Prop := fun p q => ∃ s ∈ c, s p q
    have pick : ∀ {s₁ s₂}, s₁ ∈ c → s₂ ∈ c → ∃ s ∈ c, s₁ ≤ s ∧ s₂ ≤ s := by
      intro s₁ s₂ h₁ h₂
      rcases hchain.total h₁ h₂ with g | g
      · exact ⟨s₂, h₂, g, le_rfl⟩
      · exact ⟨s₁, h₁, le_rfl, g⟩
    refine ⟨U, ⟨⟨?_, ?_, ?_, ?_, ?_⟩, ?_, ?_⟩, fun s hs p q h => ⟨s, hs, h⟩⟩
    · intro p q h; exact ⟨t, ht, (hc ht).1.of_le h⟩
    · rintro p q r ⟨s₁, h₁, g₁⟩ ⟨s₂, h₂, g₂⟩
      obtain ⟨s, hs, l₁, l₂⟩ := pick h₁ h₂
      exact ⟨s, hs, (hc hs).1.trans (l₁ _ _ g₁) (l₂ _ _ g₂)⟩
    · rintro p q z ⟨s, hs, g⟩; exact ⟨s, hs, (hc hs).1.mul z g⟩
    · rintro p q r ⟨s₁, h₁, g₁⟩ ⟨s₂, h₂, g₂⟩
      obtain ⟨s, hs, l₁, l₂⟩ := pick h₁ h₂
      exact ⟨s, hs, (hc hs).1.sup (l₁ _ _ g₁) (l₂ _ _ g₂)⟩
    · intro q; exact ⟨t, ht, (hc ht).1.one q⟩
    · rintro p q z ⟨s, hs, g⟩; exact ⟨s, hs, (hc hs).2.1 z g⟩
    · rintro ⟨s, hs, g⟩; exact (hc hs).2.2 g) (Cat R) base
  refine ⟨M, hM, hMc, fun p q h => hRM _ _ (le_cat h), hMxy, ?_⟩
  intro a b
  by_contra hne
  rw [not_or] at hne
  have forced : ∀ a b, ¬ M a b → Impose M a b x y := by
    intro a b hab
    by_contra hno
    have hin : Impose M a b ∈ G := ⟨hM.impose a b, impose_cancel hMc a b, hno⟩
    have := hmax hin (fun p q h => le_impose h)
    exact hab (this _ _ (impose_self hM a b))
  exact hMxy (of_both hM hMc (forced a b hne.1) (forced b a hne.2))

end Extension

/-! ### Archimedean cuts in a total cancellative preorder -/

section Normalize
variable [SupMul A] {T : A → A → Prop} {u : A}

/-- Upper cut: rationals `n/m` with `z^m ≤ u^n`. -/
def Up (T : A → A → Prop) (u z : A) : Set ℝ :=
  {q | ∃ m n : ℕ, 0 < m ∧ q = (n : ℝ) / m ∧ T (z ^ m) (u ^ n)}
/-- Lower cut: rationals `n/m` with `u^n ≤ z^m`. -/
def Lo (T : A → A → Prop) (u z : A) : Set ℝ :=
  {q | ∃ m n : ℕ, 0 < m ∧ q = (n : ℝ) / m ∧ T (u ^ n) (z ^ m)}

theorem pow_reflect (hT : Compat T) (hc : Cancel T) (hu1 : ¬ T u 1) {m n : ℕ}
    (h : T (u ^ m) (u ^ n)) : m ≤ n := by
  by_contra hlt
  rw [not_le] at hlt
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_lt hlt
  have h1 : T (u ^ (k + 1) * u ^ n) (1 * u ^ n) := by
    rw [one_mul, ← pow_add, show k + 1 + n = n + k + 1 by omega]; exact h
  have h2 := hc _ h1
  have h3 : T u (u ^ (k + 1)) := by
    have := hT.pow_mono u (show 1 ≤ k + 1 by omega); rwa [pow_one] at this
  exact hu1 (hT.trans h3 h2)

theorem lo_le_up (hT : Compat T) (hc : Cancel T) (hu1 : ¬ T u 1) {z : A} {q q' : ℝ}
    (hq : q ∈ Lo T u z) (hq' : q' ∈ Up T u z) : q ≤ q' := by
  obtain ⟨m', n', hm', rfl, h1⟩ := hq
  obtain ⟨m, n, hm, rfl, h2⟩ := hq'
  have g1 := hT.pow h1 m
  have g2 := hT.pow h2 m'
  rw [← pow_mul, ← pow_mul] at g1 g2
  rw [mul_comm m' m] at g1
  have key := pow_reflect hT hc hu1 (hT.trans g1 g2)
  rw [div_le_div_iff₀ (by exact_mod_cast hm') (by exact_mod_cast hm)]
  exact_mod_cast key

theorem up_nonempty (hu : PowerUnit T u) (z : A) : (Up T u z).Nonempty := by
  obtain ⟨n, hn⟩ := hu z
  exact ⟨(n : ℝ) / (1 : ℕ), 1, n, one_pos, rfl, by rwa [pow_one]⟩

theorem zero_mem_lo (hT : Compat T) (z : A) : (0 : ℝ) ∈ Lo T u z :=
  ⟨1, 0, one_pos, by simp, by simpa using hT.one z⟩

theorem up_bdd (hT : Compat T) (hc : Cancel T) (hu1 : ¬ T u 1) (z : A) :
    BddBelow (Up T u z) := ⟨0, fun _ hq => lo_le_up hT hc hu1 (zero_mem_lo hT z) hq⟩

theorem lo_bdd (hT : Compat T) (hc : Cancel T) (hu : PowerUnit T u) (hu1 : ¬ T u 1) (z : A) :
    BddAbove (Lo T u z) := by
  obtain ⟨q, hq⟩ := up_nonempty hu z
  exact ⟨q, fun _ hp => lo_le_up hT hc hu1 hp hq⟩

/-- The price read off from the cuts. -/
noncomputable def cutPrice (T : A → A → Prop) (u z : A) : ℝ := sInf (Up T u z)

theorem positive_rat (r : ℚ) (hr : 0 < r) :
    (r : ℝ) = ((r.num.toNat : ℕ) : ℝ) / ((r.den : ℕ) : ℝ) := by
  have hn : 0 ≤ r.num := le_of_lt (Rat.num_pos.mpr hr)
  rw [Rat.cast_def]
  congr 1
  rw [← Int.cast_natCast, Int.toNat_of_nonneg hn]

theorem cut_eq (hT : Compat T) (hc : Cancel T) (hu : PowerUnit T u) (hu1 : ¬ T u 1)
    (htot : ∀ a b, T a b ∨ T b a) (z : A) :
    cutPrice T u z = sSup (Lo T u z) := by
  have hLne : (Lo T u z).Nonempty := ⟨0, zero_mem_lo hT z⟩
  apply le_antisymm
  · by_contra h
    rw [not_le] at h
    obtain ⟨r, hr1, hr2⟩ := exists_rat_btwn h
    have h0 : (0 : ℝ) ≤ sSup (Lo T u z) := le_csSup (lo_bdd hT hc hu hu1 z) (zero_mem_lo hT z)
    have rpos : (0 : ℚ) < r := by exact_mod_cast lt_of_le_of_lt h0 hr1
    have hrep := positive_rat r rpos
    have hden : 0 < r.den := r.den_pos
    rcases htot (z ^ r.den) (u ^ r.num.toNat) with g | g
    · have : (r : ℝ) ∈ Up T u z := ⟨r.den, r.num.toNat, hden, hrep, g⟩
      exact absurd (csInf_le (up_bdd hT hc hu1 z) this) (not_le.mpr hr2)
    · have : (r : ℝ) ∈ Lo T u z := ⟨r.den, r.num.toNat, hden, hrep, g⟩
      exact absurd (le_csSup (lo_bdd hT hc hu hu1 z) this) (not_le.mpr hr1)
  · exact csSup_le hLne fun q hq => le_csInf (up_nonempty hu z) fun q' hq' =>
      lo_le_up hT hc hu1 hq hq'

theorem up_add (hT : Compat T) {z w : A} {q q' : ℝ} (hq : q ∈ Up T u z) (hq' : q' ∈ Up T u w) :
    q + q' ∈ Up T u (z * w) := by
  obtain ⟨m, n, hm, rfl, h1⟩ := hq
  obtain ⟨m', n', hm', rfl, h2⟩ := hq'
  refine ⟨m * m', n * m' + n' * m, Nat.mul_pos hm hm', ?_, ?_⟩
  · push_cast; field_simp
  · have g1 := hT.pow h1 m'
    have g2 := hT.pow h2 m
    rw [← pow_mul, ← pow_mul] at g1 g2
    rw [mul_pow, pow_add, mul_comm m m']
    have := hT.mul2 g1 g2
    rwa [mul_comm m' m] at this ⊢

theorem lo_add (hT : Compat T) {z w : A} {q q' : ℝ} (hq : q ∈ Lo T u z) (hq' : q' ∈ Lo T u w) :
    q + q' ∈ Lo T u (z * w) := by
  obtain ⟨m, n, hm, rfl, h1⟩ := hq
  obtain ⟨m', n', hm', rfl, h2⟩ := hq'
  refine ⟨m * m', n * m' + n' * m, Nat.mul_pos hm hm', ?_, ?_⟩
  · push_cast; field_simp
  · have g1 := hT.pow h1 m'
    have g2 := hT.pow h2 m
    rw [← pow_mul, ← pow_mul] at g1 g2
    rw [mul_pow, pow_add, mul_comm m m']
    have := hT.mul2 g1 g2
    rwa [mul_comm m' m] at this ⊢

/-- **The cut price is a tropical price for `T`, with `v u = 1`.** -/
theorem cut_isPrice (hT : Compat T) (hc : Cancel T) (hu : PowerUnit T u) (hu1 : ¬ T u 1)
    (htot : ∀ a b, T a b ∨ T b a) :
    IsPrice T (cutPrice T u) ∧ cutPrice T u u = 1 := by
  have mono : ∀ {z w : A}, T z w → cutPrice T u z ≤ cutPrice T u w := by
    intro z w h
    apply csInf_le_csInf (up_bdd hT hc hu1 z) (up_nonempty hu w)
    rintro q ⟨m, n, hm, rfl, g⟩
    exact ⟨m, n, hm, rfl, hT.trans (hT.pow h m) g⟩
  refine ⟨⟨mono, fun z w => ?_, fun z w => ?_⟩, ?_⟩
  · apply le_antisymm
    · -- subadditivity through upper cuts
      apply le_of_forall_pos_le_add
      intro ε hε
      obtain ⟨q, hq, hq1⟩ := Real.lt_sInf_add_pos (up_nonempty hu z) (half_pos hε)
      obtain ⟨q', hq', hq1'⟩ := Real.lt_sInf_add_pos (up_nonempty hu w) (half_pos hε)
      have := csInf_le (up_bdd hT hc hu1 (z * w)) (up_add hT hq hq')
      unfold cutPrice; linarith
    · -- superadditivity through lower cuts
      rw [cut_eq hT hc hu hu1 htot z, cut_eq hT hc hu hu1 htot w, cut_eq hT hc hu hu1 htot (z * w)]
      apply le_of_forall_pos_le_add
      intro ε hε
      obtain ⟨q, hq, hq1⟩ := Real.add_neg_lt_sSup ⟨0, zero_mem_lo hT z⟩ (neg_lt_zero.mpr (half_pos hε))
      obtain ⟨q', hq', hq1'⟩ := Real.add_neg_lt_sSup ⟨0, zero_mem_lo hT w⟩ (neg_lt_zero.mpr (half_pos hε))
      have := le_csSup (lo_bdd hT hc hu hu1 (z * w)) (lo_add hT hq hq')
      linarith
  · rcases htot z w with h | h
    · have e : cutPrice T u (z ⊔ w) = cutPrice T u w :=
        le_antisymm (mono (hT.sup h (hT.refl w))) (mono (hT.of_le le_sup_right))
      rw [e, max_eq_right (mono h)]
    · have e : cutPrice T u (z ⊔ w) = cutPrice T u z :=
        le_antisymm (mono (hT.sup (hT.refl z) h)) (mono (hT.of_le le_sup_left))
      rw [e, max_eq_left (mono h)]
  · have one_up : (1 : ℝ) ∈ Up T u u := ⟨1, 1, one_pos, by simp, by simpa using hT.refl u⟩
    have one_lo : (1 : ℝ) ∈ Lo T u u := ⟨1, 1, one_pos, by simp, by simpa using hT.refl u⟩
    apply le_antisymm (csInf_le (up_bdd hT hc hu1 u) one_up)
    have e := cut_eq hT hc hu hu1 htot u
    unfold cutPrice at e
    rw [e]
    exact le_csSup (lo_bdd hT hc hu hu1 u) one_lo

end Normalize

/-! ### The comparison principle -/

section Main
variable [SupMul A] {R : A → A → Prop} {u : A}

theorem price_one {v : A → ℝ} (hv : IsPrice R v) : v 1 = 0 := by
  have := hv.mul 1 1; rw [mul_one] at this; linarith

theorem price_pow {v : A → ℝ} (hv : IsPrice R v) (x : A) (n : ℕ) : v (x ^ n) = n * v x := by
  induction n with
  | zero => simp [price_one hv]
  | succ n ih => rw [pow_succ, hv.mul, ih]; push_cast; ring

theorem cat_iterate (hR : Compat R) {a b c : A} (h : R (a * c) (b * c)) (n : ℕ) :
    R (a ^ n * c) (b ^ n * c) := by
  induction n with
  | zero => simpa using hR.refl c
  | succ n ih =>
    have h1 := hR.mul_left a ih
    have h2 := hR.mul_left (b ^ n) h
    have e1 : a ^ (n + 1) * c = a * (a ^ n * c) := by rw [pow_succ]; ac_rfl
    have e2 : a * (b ^ n * c) = b ^ n * (a * c) := by ac_rfl
    have e3 : b ^ n * (b * c) = b ^ (n + 1) * c := by rw [pow_succ]; ac_rfl
    rw [e1, ← e3]; rw [e2] at h1
    exact hR.trans h1 h2

theorem cat_amortize (hR : Compat R) (hu : PowerUnit R u) {a b : A} (h : Cat R a b) :
    ∃ k : ℕ, ∀ n, R (a ^ n) (b ^ n * u ^ k) := by
  obtain ⟨c, hc⟩ := h
  obtain ⟨k, hk⟩ := hu c
  exact ⟨k, fun n => hR.trans (hR.le_mul (a ^ n) c)
    (hR.trans (cat_iterate hR hc n) (hR.mul_left _ hk))⟩

/-- **Tropical comparison principle.** If every tropical price of `R` has `v x ≤ v y`, then
for every `m` some `j > 0` has `x^(m j) ≤ y^(m j) u^j` in `R`. -/
theorem compare (hR : Compat R) (hu : PowerUnit R u) {x y : A}
    (h : ∀ v, IsPrice R v → v x ≤ v y) (m : ℕ) :
    ∃ j : ℕ, 0 < j ∧ R (x ^ (m * j)) (y ^ (m * j) * u ^ j) := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · exact ⟨1, one_pos, by simpa using hR.one u⟩
  by_contra hno
  simp only [not_exists, not_and] at hno
  have hcat : ¬ Cat R (x ^ (2 * m)) (y ^ (2 * m) * u) := by
    intro hc
    obtain ⟨k, hk⟩ := cat_amortize hR hu hc
    have g := hk (k + 1)
    have g' : R (x ^ (2 * m * (k + 1))) (y ^ (2 * m * (k + 1)) * u ^ (k + 1 + k)) := by
      have e1 : x ^ (2 * m * (k + 1)) = (x ^ (2 * m)) ^ (k + 1) := pow_mul x (2 * m) (k + 1)
      have e2 : y ^ (2 * m * (k + 1)) * u ^ (k + 1 + k) = (y ^ (2 * m) * u) ^ (k + 1) * u ^ k := by
        rw [mul_pow, ← pow_mul, pow_add, mul_assoc (y ^ _)]
      rw [e1, e2]; exact g
    apply hno (2 * (k + 1)) (by omega)
    rw [show m * (2 * (k + 1)) = 2 * m * (k + 1) by ring]
    exact hR.trans g' (hR.mul_left _ (hR.pow_mono u (by omega)))
  obtain ⟨T, hT, hTc, hRT, hTxy, htot⟩ := exists_total hR hcat
  have huT : PowerUnit T u := fun z => let ⟨n, hn⟩ := hu z; ⟨n, hRT _ _ hn⟩
  have hu1 : ¬ T u 1 := by
    intro h1
    apply hTxy
    obtain ⟨n, hn⟩ := huT (x ^ (2 * m))
    have hpow : T (u ^ n) 1 := by simpa using hT.pow h1 n
    exact hT.trans hn (hT.trans hpow (hT.one _))
  obtain ⟨hv, hvu⟩ := cut_isPrice hT hTc huT hu1 htot
  have hvR : IsPrice R (cutPrice T u) := ⟨fun g => hv.mono (hRT _ _ g), hv.mul, hv.sup⟩
  have hle := h _ hvR
  have hrev : T (y ^ (2 * m) * u) (x ^ (2 * m)) := (htot _ _).resolve_left hTxy
  have key := hv.mono hrev
  rw [hv.mul, price_pow hv, price_pow hv, hvu] at key
  have hm' : (0 : ℝ) < ((2 * m : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < 2 * m)
  nlinarith [mul_le_mul_of_nonneg_left hle hm'.le]

end Main

/-! ### Tropical extension with prescribed values and upper bounds -/

theorem nat_ratio_btwn {α β : ℝ} (h0 : 0 ≤ α) (h : α < β) :
    ∃ n m : ℕ, 0 < m ∧ α < (n : ℝ) / m ∧ (n : ℝ) / m < β := by
  obtain ⟨r, h1, h2⟩ := exists_rat_btwn h
  have rpos : (0 : ℚ) < r := by exact_mod_cast lt_of_le_of_lt h0 h1
  refine ⟨r.num.toNat, r.den, r.den_pos, ?_, ?_⟩ <;> rw [← positive_rat r rpos] <;> assumption

section Extend
variable [SupMul A] {R : A → A → Prop} {u : A} {L U : A → ℝ → Prop}

/-- Prescribed values `L` and upper bounds `U`, closed under the operations. -/
structure Constraints (L U : A → ℝ → Prop) : Prop where
  one : L 1 0
  upper : ∀ {x : A} {p : ℝ}, L x p → U x p
  mul : ∀ {x y : A} {p q : ℝ}, L x p → L y q → L (x * y) (p + q)
  mul_upper : ∀ {x y : A} {p q : ℝ}, U x p → U y q → U (x * y) (p + q)
  sup : ∀ {x y : A} {p q : ℝ}, U x p → U y q → U (x ⊔ y) (max p q)

def Consistent (R : A → A → Prop) (L U : A → ℝ → Prop) : Prop :=
  ∀ ⦃x y : A⦄ ⦃p q : ℝ⦄, L x p → U y q → R x y → p ≤ q

theorem Constraints.lpow (hC : Constraints L U) {x : A} {p : ℝ} (h : L x p) (n : ℕ) :
    L (x ^ n) (n * p) := by
  induction n with
  | zero => simpa using hC.one
  | succ n ih =>
    rw [pow_succ]
    convert hC.mul ih h using 1
    push_cast; ring

theorem Constraints.upow (hC : Constraints L U) {x : A} {p : ℝ} (h : U x p) (n : ℕ) :
    U (x ^ n) (n * p) := by
  induction n with
  | zero => simpa using hC.upper hC.one
  | succ n ih =>
    rw [pow_succ]
    convert hC.mul_upper ih h using 1
    push_cast; ring

theorem consistent_cat (hR : Compat R) (hu : PowerUnit R u) {c : ℝ} (hc : U u c)
    (hC : Constraints L U) (h : Consistent R L U) : Consistent (Cat R) L U := by
  intro x y p q hx hy hxy
  by_contra hlt
  rw [not_le] at hlt
  obtain ⟨k, hk⟩ := cat_amortize hR hu hxy
  have hpq : 0 < p - q := by linarith
  obtain ⟨n, hn⟩ := exists_nat_gt (k * c / (p - q))
  rw [div_lt_iff₀ hpq] at hn
  have key := h (hC.lpow hx n) (hC.mul_upper (hC.upow hy n) (hC.upow hc k)) (hk n)
  nlinarith

/-- Imposing `a ≤ b` and imposing `b ≤ a` cannot both break consistency. -/
theorem not_both_bad {M : A → A → Prop} (hM : Compat M) (hMc : Cancel M)
    (hC : Constraints L U) (h : Consistent M L U) (a b : A)
    (h1 : ¬ Consistent (Impose M a b) L U) (h2 : ¬ Consistent (Impose M b a) L U) : False := by
  simp only [Consistent, not_forall, not_le] at h1 h2
  obtain ⟨x, y, p, q, hx, hy, ⟨n, g1⟩, hpq⟩ := h1
  obtain ⟨x', y', p', q', hx', hy', ⟨m, g2⟩, hpq'⟩ := h2
  have k1 := impose_up hM g1 m
  have k2 := impose_up hM g2 n
  rw [add_comm m n, sup_comm b a] at k2
  have e1 : M (x * x' * b ^ (n + m)) ((y * x' ⊔ x * y') * (a ⊔ b) ^ (n + m)) := by
    have t := hM.mul x' k1
    rw [show x * b ^ (n + m) * x' = x * x' * b ^ (n + m) by ac_rfl,
      show y * (a ⊔ b) ^ (n + m) * x' = y * x' * (a ⊔ b) ^ (n + m) by ac_rfl] at t
    exact hM.trans t (hM.of_le (mul_le_mul_of_le _ le_sup_left))
  have e2 : M (x * x' * a ^ (n + m)) ((y * x' ⊔ x * y') * (a ⊔ b) ^ (n + m)) := by
    have t := hM.mul x k2
    rw [show x' * a ^ (n + m) * x = x * x' * a ^ (n + m) by ac_rfl,
      show y' * (a ⊔ b) ^ (n + m) * x = x * y' * (a ⊔ b) ^ (n + m) by ac_rfl] at t
    exact hM.trans t (hM.of_le (mul_le_mul_of_le _ le_sup_right))
  have e3 := hM.sup e2 e1
  rw [← mul_sup'] at e3
  have e4 := hM.mul ((a ⊔ b) ^ (n + m)) e3
  rw [mul_assoc (x * x'), mul_assoc (y * x' ⊔ x * y'), ← pow_add] at e4
  have e5 : x * x' * (a ⊔ b) ^ (n + m + (n + m)) ≤
      x * x' * ((a ^ (n + m) ⊔ b ^ (n + m)) * (a ⊔ b) ^ (n + m)) :=
    mul_le_mul_left_of_le _ (binomial_double a b (n + m))
  have e6 := hMc _ (hM.trans (hM.of_le e5) e4)
  have := h (hC.mul hx hx')
    (hC.sup (hC.mul_upper hy (hC.upper hx')) (hC.mul_upper (hC.upper hx) hy')) e6
  rcases le_max_iff.mp this with g | g <;> linarith

/-- **Zorn step.** A total, cancellative, consistent compatible preorder containing `R`. -/
theorem exists_good (hR : Compat R) (hu : PowerUnit R u) {c : ℝ} (hc : U u c)
    (hC : Constraints L U) (h : Consistent R L U) :
    ∃ M : A → A → Prop, Compat M ∧ Cancel M ∧ Consistent M L U ∧ (∀ p q, R p q → M p q) ∧
      ∀ a b, M a b ∨ M b a := by
  let G : Set (A → A → Prop) := {S | Compat S ∧ Cancel S ∧ Consistent S L U}
  have base : Cat R ∈ G := ⟨hR.cat, cat_cancel, consistent_cat hR hu hc hC h⟩
  obtain ⟨M, hRM, ⟨hM, hMc, hMcon⟩, hmax⟩ := zorn_le_nonempty₀ G (by
    intro ch hch hchain t ht
    let V : A → A → Prop := fun p q => ∃ s ∈ ch, s p q
    have pick : ∀ {s₁ s₂}, s₁ ∈ ch → s₂ ∈ ch → ∃ s ∈ ch, s₁ ≤ s ∧ s₂ ≤ s := by
      intro s₁ s₂ h₁ h₂
      rcases hchain.total h₁ h₂ with g | g
      · exact ⟨s₂, h₂, g, le_rfl⟩
      · exact ⟨s₁, h₁, le_rfl, g⟩
    refine ⟨V, ⟨⟨?_, ?_, ?_, ?_, ?_⟩, ?_, ?_⟩, fun s hs p q g => ⟨s, hs, g⟩⟩
    · intro p q g; exact ⟨t, ht, (hch ht).1.of_le g⟩
    · rintro p q r ⟨s₁, h₁, g₁⟩ ⟨s₂, h₂, g₂⟩
      obtain ⟨s, hs, l₁, l₂⟩ := pick h₁ h₂
      exact ⟨s, hs, (hch hs).1.trans (l₁ _ _ g₁) (l₂ _ _ g₂)⟩
    · rintro p q z ⟨s, hs, g⟩; exact ⟨s, hs, (hch hs).1.mul z g⟩
    · rintro p q r ⟨s₁, h₁, g₁⟩ ⟨s₂, h₂, g₂⟩
      obtain ⟨s, hs, l₁, l₂⟩ := pick h₁ h₂
      exact ⟨s, hs, (hch hs).1.sup (l₁ _ _ g₁) (l₂ _ _ g₂)⟩
    · intro q; exact ⟨t, ht, (hch ht).1.one q⟩
    · rintro p q z ⟨s, hs, g⟩; exact ⟨s, hs, (hch hs).2.1 z g⟩
    · intro x y p q hx hy hxy
      obtain ⟨s, hs, g⟩ := hxy
      exact (hch hs).2.2 hx hy g) (Cat R) base
  refine ⟨M, hM, hMc, hMcon, fun p q g => hRM _ _ (le_cat g), ?_⟩
  intro a b
  by_contra hne
  rw [not_or] at hne
  have bad : ∀ a b, ¬ M a b → ¬ Consistent (Impose M a b) L U := by
    intro a b hab hcon
    have hin : Impose M a b ∈ G := ⟨hM.impose a b, impose_cancel hMc a b, hcon⟩
    exact hab (hmax hin (fun p q g => le_impose g) _ _ (impose_self hM a b))
  exact not_both_bad hM hMc hC hMcon a b (bad a b hne.1) (bad b a hne.2)

/-- **Tropical extension.** Under the constraint closure and consistency conditions there is
a tropical price with the prescribed values on `L` and below the bounds on `U`. -/
theorem extend (hR : Compat R) (hu : PowerUnit R u) {c : ℝ} (hc : U u c)
    (hC : Constraints L U) (h : Consistent R L U) :
    ∃ v : A → ℝ, IsPrice R v ∧ (∀ x p, L x p → v x = p) ∧ (∀ x p, U x p → v x ≤ p) := by
  by_cases hex : ∃ w d, L w d ∧ 0 < d
  swap
  · refine ⟨fun _ => 0, ⟨fun _ => le_rfl, fun _ _ => by ring, fun _ _ => by simp⟩, ?_, ?_⟩
    · intro x p hx
      show (0 : ℝ) = p
      have h0 := h hC.one (hC.upper hx) (hR.one x)
      by_contra hne
      exact hex ⟨x, p, hx, lt_of_le_of_ne h0 hne⟩
    · intro x p hx
      show (0 : ℝ) ≤ p
      exact h hC.one hx (hR.one x)
  obtain ⟨w, d, hw, hd⟩ := hex
  obtain ⟨M, hM, hMc, hMcon, hRM, htot⟩ := exists_good hR hu hc hC h
  have huM : PowerUnit M u := fun z => let ⟨n, hn⟩ := hu z; ⟨n, hRM _ _ hn⟩
  have hu1 : ¬ M u 1 := by
    intro h1
    obtain ⟨n, hn⟩ := huM w
    have hpow : M (u ^ n) 1 := by simpa using hM.pow h1 n
    have := hMcon hw (hC.upper hC.one) (hM.trans hn hpow)
    linarith
  obtain ⟨hv, hvu⟩ := cut_isPrice hM hMc huM hu1 htot
  have vnn : ∀ z, 0 ≤ cutPrice M u z := fun z => by
    have := hv.mono (hM.one z); rwa [price_one hv] at this
  have hc0 : 0 ≤ c := h hC.one hc (hR.one u)
  have vw : 0 < cutPrice M u w := by
    by_contra hle
    have hv0 : cutPrice M u w = 0 := le_antisymm (not_lt.mp hle) (vnn w)
    have hlt : sInf (Up M u w) < d / (c + 1) := by
      have e : sInf (Up M u w) = cutPrice M u w := rfl
      rw [e, hv0]; positivity
    obtain ⟨r, ⟨m, n, hm, rfl, hmn⟩, hr⟩ := exists_lt_of_csInf_lt (up_nonempty huM w) hlt
    have key := hMcon (hC.lpow hw m) (hC.upow hc n) hmn
    rw [div_lt_div_iff₀ (by exact_mod_cast hm) (by linarith)] at hr
    have n0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    nlinarith
  have upper : ∀ y q, U y q → cutPrice M u y * d ≤ q * cutPrice M u w := by
    intro y q hy
    by_contra hlt
    rw [not_le] at hlt
    have q0 : 0 ≤ q := h hC.one hy (hR.one y)
    have hab : q / d < cutPrice M u y / cutPrice M u w := by
      rw [div_lt_div_iff₀ hd vw]; exact hlt
    obtain ⟨n, m, hm, h1, h2⟩ := nat_ratio_btwn (div_nonneg q0 hd.le) hab
    have hm' : (0 : ℝ) < m := by exact_mod_cast hm
    rw [div_lt_div_iff₀ hd hm'] at h1
    rw [div_lt_div_iff₀ hm' vw] at h2
    rcases htot (y ^ m) (w ^ n) with g | g
    · have := hv.mono g
      rw [price_pow hv, price_pow hv] at this
      nlinarith
    · have := hMcon (hC.lpow hw n) (hC.upow hy m) g
      nlinarith
  have lower : ∀ x p, L x p → p * cutPrice M u w ≤ cutPrice M u x * d := by
    intro x p hx
    by_contra hlt
    rw [not_le] at hlt
    have hab : cutPrice M u x / cutPrice M u w < p / d := by
      rw [div_lt_div_iff₀ vw hd]; exact hlt
    obtain ⟨n, m, hm, h1, h2⟩ := nat_ratio_btwn (div_nonneg (vnn x) vw.le) hab
    have hm' : (0 : ℝ) < m := by exact_mod_cast hm
    rw [div_lt_div_iff₀ vw hm'] at h1
    rw [div_lt_div_iff₀ hm' hd] at h2
    rcases htot (x ^ m) (w ^ n) with g | g
    · have := hMcon (hC.lpow hx m) (hC.upow (hC.upper hw) n) g
      nlinarith
    · have := hv.mono g
      rw [price_pow hv, price_pow hv] at this
      nlinarith
  have lam : 0 ≤ d / cutPrice M u w := div_nonneg hd.le vw.le
  refine ⟨fun z => d / cutPrice M u w * cutPrice M u z, ⟨?_, ?_, ?_⟩, ?_, ?_⟩
  · intro x y g
    exact mul_le_mul_of_nonneg_left (hv.mono (hRM _ _ g)) lam
  · intro x y
    beta_reduce
    rw [hv.mul]; ring
  · intro x y
    beta_reduce
    rw [hv.sup, mul_max_of_nonneg _ _ lam]
  · intro x p hx
    have h1 := upper x p (hC.upper hx)
    have h2 := lower x p hx
    beta_reduce
    rw [div_mul_eq_mul_div, div_eq_iff vw.ne']
    apply le_antisymm <;> nlinarith
  · intro y q hy
    have h1 := upper y q hy
    beta_reduce
    rw [div_mul_eq_mul_div, div_le_iff₀ vw]
    nlinarith

end Extend

end ClassChebotarev.Tropical


/-! ### Comparison bridge: OpenAI's statements from our proofs

**[OpenAI]** names are written out in full, so each statement below is exactly OpenAI's,
not ours. They are used only as the statements being replaced. -/

namespace ClassChebotarev.TropicalBridge

local notation "OSup" => OAI.NumberTheory.Transcendence.Tensor.Tropical.SupDistrib
local notation "OCompat" => OAI.NumberTheory.Transcendence.Tensor.Tropical.Compatible
local notation "OUnit" => OAI.NumberTheory.Transcendence.Tensor.Tropical.IsPowerUnit
local notation "OPrice" => OAI.NumberTheory.Transcendence.Tensor.Tropical.IsPrice
local notation "OConstraints" => OAI.NumberTheory.Transcendence.Tensor.Tropical.Constraints
local notation "OConsistent" => OAI.NumberTheory.Transcendence.Tensor.Tropical.Consistent

variable {A : Type*} [CommMonoid A] [SemilatticeSup A]

theorem ours_supMul [OSup A] : ClassChebotarev.Tropical.SupMul A :=
  ⟨OAI.NumberTheory.Transcendence.Tensor.Tropical.SupDistrib.sup_mul⟩

theorem ours_compat {R : A → A → Prop} (hR : OCompat R) : ClassChebotarev.Tropical.Compat R :=
  ⟨hR.of_le, hR.trans, fun z g => hR.mul_right z g, hR.sup_le, hR.one_le⟩

/-- OpenAI's `Tropical.Compatible.iterates`, from `ClassChebotarev.Tropical.compare`. -/
theorem oai_iterates [OSup A] {R : A → A → Prop} {u x y : A} (hR : OCompat R) (hu : OUnit R u)
    (h : ∀ v, OPrice R v → v x ≤ v y) (m : ℕ) :
    ∃ j : ℕ, 0 < j ∧ R (x ^ (m * j)) (y ^ (m * j) * u ^ j) := by
  haveI := ours_supMul (A := A)
  exact ClassChebotarev.Tropical.compare (ours_compat hR) hu
    (fun v hv => h v ⟨hv.mono, hv.mul, hv.sup⟩) m

/-- OpenAI's `Tropical.Compatible.extend`, from `ClassChebotarev.Tropical.extend`. -/
theorem oai_extend [OSup A] {R : A → A → Prop} {u : A} {c : ℝ} {L U : A → ℝ → Prop}
    (hR : OCompat R) (hu : OUnit R u) (hc : U u c) (hC : OConstraints L U)
    (h : OConsistent R L U) :
    ∃ v, OPrice R v ∧ (∀ x p, L x p → v x = p) ∧ (∀ x p, U x p → v x ≤ p) := by
  haveI := ours_supMul (A := A)
  have hC' : ClassChebotarev.Tropical.Constraints L U :=
    ⟨hC.one, fun g => hC.upper g, fun g g' => hC.mul g g', fun g g' => hC.mul_upper g g',
      fun g g' => hC.sup g g'⟩
  obtain ⟨v, hv, h1, h2⟩ := ClassChebotarev.Tropical.extend (ours_compat hR) hu hc hC' h
  exact ⟨v, ⟨hv.mono, hv.mul, hv.sup⟩, h1, h2⟩

end ClassChebotarev.TropicalBridge

#check @OAI.NumberTheory.Transcendence.Tensor.Tropical.Compatible.iterates
#check @ClassChebotarev.TropicalBridge.oai_iterates
#check @OAI.NumberTheory.Transcendence.Tensor.Tropical.Compatible.extend
#check @ClassChebotarev.TropicalBridge.oai_extend
#print axioms ClassChebotarev.TropicalBridge.oai_iterates
#print axioms ClassChebotarev.TropicalBridge.oai_extend

/-! ### Reviewer additions (24 Dec): exact-type check and non-vacuity -/

namespace ClassChebotarev.ReviewCheck

/-- The statement of OpenAI's `iterates`, taken verbatim with `type_of%`, follows from ours. -/
theorem iterates_exact :
    type_of% @OAI.NumberTheory.Transcendence.Tensor.Tropical.Compatible.iterates :=
  fun {_A} _ _ {_R} {_u _x _y} _ hR hu h m =>
    ClassChebotarev.TropicalBridge.oai_iterates hR hu h m

/-- Same for `extend`. -/
theorem extend_exact :
    type_of% @OAI.NumberTheory.Transcendence.Tensor.Tropical.Compatible.extend :=
  fun {_A} _ _ {_R} {_u} {_L _U} {_c} _ hR hu hc hC h =>
    ClassChebotarev.TropicalBridge.oai_extend hR hu hc hC h

open ClassChebotarev.Tropical

/-- Non-vacuity: `Multiplicative ℕ` with `max` satisfies every hypothesis of `compare`. -/
instance : SupMul (Multiplicative ℕ) :=
  ⟨fun a b c => by
    apply Multiplicative.toAdd.injective
    show max (Multiplicative.toAdd a) (Multiplicative.toAdd b) + Multiplicative.toAdd c =
      max (Multiplicative.toAdd a + Multiplicative.toAdd c) (Multiplicative.toAdd b + Multiplicative.toAdd c)
    exact (max_add_add_right (Multiplicative.toAdd a : ℕ) (Multiplicative.toAdd b) (Multiplicative.toAdd c)).symm⟩

theorem compat_le : Compat (fun x y : Multiplicative ℕ => x ≤ y) where
  of_le h := h
  trans h g := le_trans h g
  mul z h := by
    show Multiplicative.toAdd _ + Multiplicative.toAdd z ≤ Multiplicative.toAdd _ + Multiplicative.toAdd z
    exact Nat.add_le_add_right h _
  sup h g := sup_le h g
  one x := Nat.zero_le (Multiplicative.toAdd x)

theorem unit_one : PowerUnit (fun x y : Multiplicative ℕ => x ≤ y) (Multiplicative.ofAdd 1) :=
  fun x => ⟨Multiplicative.toAdd x, by
    show Multiplicative.toAdd x ≤ Multiplicative.toAdd (Multiplicative.ofAdd 1 ^ Multiplicative.toAdd x)
    simp⟩

/-- A nonzero price exists, so the price hypothesis of `compare` is not vacuous either. -/
theorem price_id : IsPrice (fun x y : Multiplicative ℕ => x ≤ y)
    (fun x : Multiplicative ℕ => ((Multiplicative.toAdd x : ℕ) : ℝ)) where
  mono h := by exact_mod_cast h
  mul x y := by
    show ((Multiplicative.toAdd x + Multiplicative.toAdd y : ℕ) : ℝ) = _
    push_cast; ring
  sup x y := by
    show ((max (Multiplicative.toAdd x) (Multiplicative.toAdd y) : ℕ) : ℝ) = _
    push_cast; rfl

end ClassChebotarev.ReviewCheck

#print axioms ClassChebotarev.ReviewCheck.iterates_exact
#print axioms ClassChebotarev.ReviewCheck.extend_exact
#print axioms ClassChebotarev.ReviewCheck.price_id
