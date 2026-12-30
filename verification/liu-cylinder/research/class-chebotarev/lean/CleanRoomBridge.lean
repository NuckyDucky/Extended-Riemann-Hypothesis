import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Order.Zorn
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Algebra.Group.Hom.Defs
import Mathlib.Tactic.Common
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import OAI.NumberTheory.Transcendence.Tensor.Tropical.Separation

/-!
# Clean-room proofs: tropical comparison and extension theorems

Written from the published literature only (see `NOTES.md` for the source of each step):
* T. Fritz, *Abstract Vergleichsstellensätze for preordered semifields and semirings I*
  (arXiv:2003.13835), Lemma 5.1, Lemmas 6.3–6.4, Prop. 6.5, Thm. 6.6, Thm. 4.2, Thm. 7.15,
  Thm. 7.17;
* the overall scheme (maximal preorders are total, then a Hölder-type embedding into the reals)
  is Strassen's (1988), as rederived in Fritz, AV I, §8; Strassen's paper, Zuiddam's thesis and
  the Wigderson–Zuiddam survey were not consulted directly (not on arXiv).

Main results (namespace `CleanRoom.Tropical`): `lemmaA`, `theoremC`, `theoremE`, `theoremI`.
-/

namespace CleanRoom.Tropical

/-! ## Hypothesis packages -/

/-- Hypothesis (D): multiplication distributes over binary joins. -/
def SupMulDistrib (A : Type*) [CommMonoid A] [SemilatticeSup A] : Prop :=
  ∀ a b c : A, (a ⊔ b) * c = a * c ⊔ b * c

/-- Hypotheses (R1)–(R5) on a relation `R`. -/
structure RelAxioms {A : Type*} [CommMonoid A] [SemilatticeSup A] (R : A → A → Prop) :
    Prop where
  /-- (R1) -/
  of_le : ∀ {x y : A}, x ≤ y → R x y
  /-- (R2) -/
  trans : ∀ {x y z : A}, R x y → R y z → R x z
  /-- (R3) -/
  mul_right : ∀ {x y : A} (z : A), R x y → R (x * z) (y * z)
  /-- (R4) -/
  sup_le : ∀ {x y z : A}, R x z → R y z → R (x ⊔ y) z
  /-- (R5) -/
  one_le : ∀ x : A, R 1 x

/-- `u` is a power unit for `R`: every `x` lies below some power of `u`. -/
def IsPowerUnit {A : Type*} [Monoid A] (R : A → A → Prop) (u : A) : Prop :=
  ∀ x : A, ∃ n : ℕ, R x (u ^ n)

/-- A price for a relation `S`: (P1) monotone, (P2) multiplicative-to-additive,
(P3) joins to maxima. -/
structure IsPrice {B : Type*} [Mul B] [Max B] (S : B → B → Prop) (v : B → ℝ) : Prop where
  /-- (P1) -/
  mono : ∀ {x y : B}, S x y → v x ≤ v y
  /-- (P2) -/
  map_mul : ∀ x y : B, v (x * y) = v x + v y
  /-- (P3) -/
  map_sup : ∀ x y : B, v (x ⊔ y) = max (v x) (v y)

/-! ## Lemma A -/

/-- **Lemma A.** -/
theorem lemmaA {x y c : ℝ} (h : ∀ n : ℕ, 0 < n → (n : ℝ) * x ≤ n * y + c) : x ≤ y := by
  by_contra hxy
  push Not at hxy
  have hpos : 0 < x - y := sub_pos.mpr hxy
  obtain ⟨n, hn⟩ := exists_nat_gt (c / (x - y))
  have h1 := h (n + 1) (Nat.succ_pos n)
  rw [div_lt_iff₀ hpos] at hn
  push_cast at h1
  nlinarith

/-! ## Elementary facts about prices -/

namespace IsPrice

variable {B : Type*} [Monoid B] [Max B] {S : B → B → Prop} {v : B → ℝ}

theorem map_one (hv : IsPrice S v) : v 1 = 0 := by
  have h := hv.map_mul 1 1
  rw [mul_one] at h
  linarith

theorem map_pow (hv : IsPrice S v) (a : B) (n : ℕ) : v (a ^ n) = n * v a := by
  induction n with
  | zero => simp [hv.map_one]
  | succ n ih =>
    rw [pow_succ, hv.map_mul, ih]
    push_cast
    ring

end IsPrice

/-! ## Elementary algebra in `A` -/

section Basic

variable {A : Type*} [CommMonoid A] [SemilatticeSup A]

theorem mul_sup_of (hD : SupMulDistrib A) (a b c : A) : a * (b ⊔ c) = a * b ⊔ a * c := by
  rw [mul_comm a (b ⊔ c), hD b c a, mul_comm b a, mul_comm c a]

theorem mul_le_mul_of (hD : SupMulDistrib A) {a b : A} (h : a ≤ b) (c : A) :
    a * c ≤ b * c := by
  have e : (a ⊔ b) * c = a * c ⊔ b * c := hD a b c
  rw [sup_eq_right.mpr h] at e
  calc a * c ≤ a * c ⊔ b * c := le_sup_left
    _ = b * c := e.symm

theorem mul_le_mul_of' (hD : SupMulDistrib A) {a b c d : A} (h1 : a ≤ b) (h2 : c ≤ d) :
    a * c ≤ b * d :=
  calc a * c ≤ b * c := mul_le_mul_of hD h1 c
    _ = c * b := mul_comm _ _
    _ ≤ d * b := mul_le_mul_of hD h2 b
    _ = b * d := mul_comm _ _

end Basic

theorem rel_congr {A : Type*} {R : A → A → Prop} {x y x' y' : A} (h : R x y) (hx : x = x')
    (hy : y = y') : R x' y' := hx ▸ hy ▸ h

/-! ## Consequences of (R1)–(R5) -/

namespace RelAxioms

variable {A : Type*} [CommMonoid A] [SemilatticeSup A] {R : A → A → Prop}

theorem refl (hR : RelAxioms R) (x : A) : R x x := hR.of_le le_rfl

theorem mul_left (hR : RelAxioms R) (z : A) {x y : A} (h : R x y) : R (z * x) (z * y) :=
  rel_congr (hR.mul_right z h) (mul_comm x z) (mul_comm y z)

theorem mul_both (hR : RelAxioms R) {a b c d : A} (h1 : R a b) (h2 : R c d) :
    R (a * c) (b * d) :=
  hR.trans (hR.mul_right c h1) (hR.mul_left b h2)

theorem pow_both (hR : RelAxioms R) {a b : A} (h : R a b) (n : ℕ) : R (a ^ n) (b ^ n) := by
  induction n with
  | zero => rw [pow_zero, pow_zero]; exact hR.refl 1
  | succ n ih => rw [pow_succ, pow_succ]; exact hR.mul_both ih h

theorem sup_both (hR : RelAxioms R) {a b c d : A} (h1 : R a b) (h2 : R c d) :
    R (a ⊔ c) (b ⊔ d) :=
  hR.sup_le (hR.trans h1 (hR.of_le le_sup_left)) (hR.trans h2 (hR.of_le le_sup_right))

theorem le_mul (hR : RelAxioms R) (a b : A) : R a (a * b) :=
  rel_congr (hR.mul_left a (hR.one_le b)) (mul_one a) rfl

theorem pow_le_pow (hR : RelAxioms R) (u : A) {m n : ℕ} (h : m ≤ n) : R (u ^ m) (u ^ n) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
  rw [pow_add]
  exact hR.le_mul _ _

/-- Iterating a comparison with a common factor. -/
theorem pow_cancel (hR : RelAxioms R) {s t z : A} (h : R (s * z) (t * z)) (k : ℕ) :
    R (s ^ k * z) (t ^ k * z) := by
  induction k with
  | zero => rw [pow_zero, pow_zero]; exact hR.refl _
  | succ k ih =>
    have h1 : R (s ^ (k + 1) * z) (s ^ k * (t * z)) :=
      rel_congr (hR.mul_left (s ^ k) h) (by rw [pow_succ]; ac_rfl) rfl
    have h2 : R (s ^ k * (t * z)) (t ^ (k + 1) * z) :=
      rel_congr (hR.mul_right t ih) (by ac_rfl) (by rw [pow_succ]; ac_rfl)
    exact hR.trans h1 h2

/-- Asymptotic cancellation of a common factor, paid for by a fixed power of the unit. -/
theorem asymp_cancel (hR : RelAxioms R) {u : A} (hu : IsPowerUnit R u) {s t z : A}
    (h : R (s * z) (t * z)) : ∃ M : ℕ, ∀ k : ℕ, R (s ^ k) (t ^ k * u ^ M) := by
  obtain ⟨M, hM⟩ := hu z
  exact ⟨M, fun k => hR.trans (hR.le_mul _ z) (hR.trans (hR.pow_cancel h k) (hR.mul_left _ hM))⟩

/-- If some power of `u` falls below a smaller power, then everything is below a fixed power. -/
theorem all_le_of_degenerate (hR : RelAxioms R) {u : A} (hu : IsPowerUnit R u) {n k : ℕ}
    (hkn : k < n) (h : R (u ^ n) (u ^ k)) : ∀ a, R a (u ^ k) := by
  have h1 : R (u ^ (k + 1)) (u ^ k) := hR.trans (hR.pow_le_pow u (Nat.succ_le_of_lt hkn)) h
  have h2 : ∀ i : ℕ, R (u ^ (k + i)) (u ^ k) := by
    intro i
    induction i with
    | zero => exact hR.refl _
    | succ i ih =>
      have h3 : R (u ^ (k + i) * u) (u ^ k * u) := hR.mul_right u ih
      rw [← pow_succ, ← pow_succ] at h3
      exact hR.trans h3 h1
  intro a
  obtain ⟨j, hj⟩ := hu a
  rcases le_total j k with hjk | hkj
  · exact hR.trans hj (hR.pow_le_pow u hjk)
  · obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le hkj
    exact hR.trans hj (h2 i)

end RelAxioms

/-! ## Join-polynomials evaluated at `a`, `b` and `a ⊔ b`

`Tri a b p q r` says that `(p, q, r) = (P a, P b, P (a ⊔ b))` for a join-polynomial `P` with
coefficients in `A` (built from constants and the variable by products and joins).  This is the
idempotent version of the polynomial witnesses in Fritz, AV I, Lemma 6.3(a). -/

section Tri

variable {A : Type*} [CommMonoid A] [SemilatticeSup A]

inductive Tri (a b : A) : A → A → A → Prop
  | const (k : A) : Tri a b k k k
  | var : Tri a b a b (a ⊔ b)
  | mul {p q r p' q' r' : A} :
      Tri a b p q r → Tri a b p' q' r' → Tri a b (p * p') (q * q') (r * r')
  | sup {p q r p' q' r' : A} :
      Tri a b p q r → Tri a b p' q' r' → Tri a b (p ⊔ p') (q ⊔ q') (r ⊔ r')

theorem Tri.le (hD : SupMulDistrib A) {a b p q r : A} (h : Tri a b p q r) :
    p ≤ r ∧ q ≤ r := by
  induction h with
  | const k => exact ⟨le_rfl, le_rfl⟩
  | var => exact ⟨le_sup_left, le_sup_right⟩
  | mul _ _ ih1 ih2 => exact ⟨mul_le_mul_of' hD ih1.1 ih2.1, mul_le_mul_of' hD ih1.2 ih2.2⟩
  | sup _ _ ih1 ih2 => exact ⟨sup_le_sup ih1.1 ih2.1, sup_le_sup ih1.2 ih2.2⟩

theorem Tri.swap {a b p q r : A} (h : Tri a b p q r) : Tri b a q p r := by
  induction h with
  | const k => exact Tri.const k
  | var => rw [sup_comm]; exact Tri.var
  | mul _ _ ih1 ih2 => exact Tri.mul ih1 ih2
  | sup _ _ ih1 ih2 => exact Tri.sup ih1 ih2

theorem constStep (hD : SupMulDistrib A) {k q' r' : A} (hq : q' ≤ r') :
    k * q' ⊔ r' * k = k * r' := by
  rw [mul_comm r' k]
  apply sup_eq_right.mpr
  rw [mul_comm k q', mul_comm k r']
  exact mul_le_mul_of hD hq k

theorem supStep (hD : SupMulDistrib A) {r1 r2 p1 p2 q' r' : A}
    (h1 : r1 * q' ⊔ r' * p1 = r1 * r') (h2 : r2 * q' ⊔ r' * p2 = r2 * r') :
    (r1 ⊔ r2) * q' ⊔ r' * (p1 ⊔ p2) = (r1 ⊔ r2) * r' := by
  rw [hD r1 r2 q', mul_sup_of hD r' p1 p2, hD r1 r2 r', ← h1, ← h2]
  ac_rfl

theorem mulStep (hD : SupMulDistrib A) {r1 r2 p1 p2 q' r' : A}
    (h1 : r1 * q' ⊔ r' * p1 = r1 * r') (h2 : r2 * q' ⊔ r' * p2 = r2 * r')
    (hp1 : p1 ≤ r1) (hp2 : p2 ≤ r2) (hq : q' ≤ r') :
    (r1 * r2) * q' ⊔ r' * (p1 * p2) = (r1 * r2) * r' := by
  apply le_antisymm
  · apply sup_le
    · rw [mul_comm (r1 * r2) q', mul_comm (r1 * r2) r']
      exact mul_le_mul_of hD hq _
    · rw [mul_comm (r1 * r2) r']
      exact mul_le_mul_of' hD le_rfl (mul_le_mul_of' hD hp1 hp2)
  · have e : (r1 * r2) * r' = (r1 * r2) * q' ⊔ (r1 * q' * p2 ⊔ r' * (p1 * p2)) := by
      calc (r1 * r2) * r' = r1 * (r2 * r') := mul_assoc _ _ _
        _ = r1 * (r2 * q' ⊔ r' * p2) := by rw [h2]
        _ = r1 * (r2 * q') ⊔ (r1 * r') * p2 := by
          rw [mul_sup_of hD, mul_assoc r1 r' p2]
        _ = r1 * (r2 * q') ⊔ (r1 * q' ⊔ r' * p1) * p2 := by rw [h1]
        _ = (r1 * r2) * q' ⊔ (r1 * q' * p2 ⊔ r' * (p1 * p2)) := by
          rw [hD (r1 * q') (r' * p1) p2, mul_assoc r' p1 p2, mul_assoc r1 r2 q']
    rw [e]
    refine sup_le le_sup_left (sup_le ?_ le_sup_right)
    apply le_sup_of_le_left
    calc r1 * q' * p2 ≤ r1 * q' * r2 := by
          rw [mul_comm (r1 * q') p2, mul_comm (r1 * q') r2]
          exact mul_le_mul_of hD hp2 _
      _ = r1 * r2 * q' := by ac_rfl

/-- The identity `c * Q(b) ⊔ a * Q(c) = c * Q(c)` for `c = a ⊔ b`. -/
theorem Tri.psi (hD : SupMulDistrib A) {a b p q r : A} (h : Tri a b p q r) :
    (a ⊔ b) * q ⊔ r * a = (a ⊔ b) * r := by
  induction h with
  | const k =>
    apply sup_eq_left.mpr
    rw [mul_comm k a]
    exact mul_le_mul_of hD le_sup_left k
  | var =>
    rw [mul_sup_of hD (a ⊔ b) a b]
    exact sup_comm _ _
  | @mul p1 q1 r1 p2 q2 r2 hP1 hP2 ih1 ih2 =>
    have e1 : r1 * a ⊔ (a ⊔ b) * q1 = r1 * (a ⊔ b) := by
      rw [sup_comm (r1 * a), ih1]; exact mul_comm _ _
    have e2 : r2 * a ⊔ (a ⊔ b) * q2 = r2 * (a ⊔ b) := by
      rw [sup_comm (r2 * a), ih2]; exact mul_comm _ _
    have key := mulStep hD e1 e2 (hP1.le hD).2 (hP2.le hD).2 (le_sup_left : a ≤ a ⊔ b)
    rw [sup_comm ((a ⊔ b) * (q1 * q2)), key]
    exact mul_comm _ _
  | @sup p1 q1 r1 p2 q2 r2 hP1 hP2 ih1 ih2 =>
    have e1 : r1 * a ⊔ (a ⊔ b) * q1 = r1 * (a ⊔ b) := by
      rw [sup_comm (r1 * a), ih1]; exact mul_comm _ _
    have e2 : r2 * a ⊔ (a ⊔ b) * q2 = r2 * (a ⊔ b) := by
      rw [sup_comm (r2 * a), ih2]; exact mul_comm _ _
    have key := supStep hD e1 e2
    rw [sup_comm ((a ⊔ b) * (q1 ⊔ q2)), key]
    exact mul_comm _ _

/-- Idempotent analogue of Fritz, AV I, Lemma 5.1:
`P(c) Q(b) ⊔ Q(c) P(a) = P(c) Q(c)` for `c = a ⊔ b`. -/
theorem Tri.phi (hD : SupMulDistrib A) {a b p q r p' q' r' : A} (hP : Tri a b p q r)
    (hQ : Tri a b p' q' r') : r * q' ⊔ r' * p = r * r' := by
  have hQle := hQ.le hD
  have hpsi := hQ.psi hD
  induction hP with
  | const k => exact constStep hD hQle.2
  | var => exact hpsi
  | @mul p1 q1 r1 p2 q2 r2 hP1 hP2 ih1 ih2 =>
    exact mulStep hD ih1 ih2 (hP1.le hD).1 (hP2.le hD).1 hQle.2
  | @sup p1 q1 r1 p2 q2 r2 hP1 hP2 ih1 ih2 =>
    exact supStep hD ih1 ih2

/-- The same identity with the roles of `a` and `b` exchanged. -/
theorem Tri.phi' (hD : SupMulDistrib A) {a b p q r p' q' r' : A} (hP : Tri a b p q r)
    (hQ : Tri a b p' q' r') : r * p' ⊔ r' * q = r * r' :=
  Tri.phi hD hP.swap hQ.swap

end Tri

/-! ## One-step extensions of a relation

`Ext R a b` contains `R` and the new pair `(a, b)`; it is the idempotent analogue of the
semiring preorder generated by adjoining `a ≤ b` (Fritz, AV I, Lemma 6.3(a)), with an extra
multiplier `w` standing in for division in a semifield. -/

section Ext

variable {A : Type*} [CommMonoid A] [SemilatticeSup A] {R : A → A → Prop}

def Ext (R : A → A → Prop) (a b s t : A) : Prop :=
  ∃ w p q r : A, Tri a b p q r ∧ R (s * w) p ∧ R q (t * w)

theorem Ext.of_rel (hR : RelAxioms R) (a b : A) {s t : A} (h : R s t) : Ext R a b s t :=
  ⟨1, t, t, t, Tri.const t, rel_congr h (mul_one s).symm rfl,
    rel_congr (hR.refl t) rfl (mul_one t).symm⟩

theorem Ext.new (hR : RelAxioms R) (a b : A) : Ext R a b a b :=
  ⟨1, a, b, a ⊔ b, Tri.var, rel_congr (hR.refl a) (mul_one a).symm rfl,
    rel_congr (hR.refl b) rfl (mul_one b).symm⟩

theorem Ext.relAxioms (hD : SupMulDistrib A) (hR : RelAxioms R) (a b : A) :
    RelAxioms (Ext R a b) where
  of_le h := Ext.of_rel hR a b (hR.of_le h)
  trans := fun {s t r0} h h' => by
    obtain ⟨w, p, q, r, hT, h1, h2⟩ := h
    obtain ⟨w', p', q', r', hT', h1', h2'⟩ := h'
    exact ⟨w * (t * w'), p * p', q * q', r * r', Tri.mul hT hT',
      rel_congr (hR.mul_both h1 h1') (by ac_rfl) rfl,
      rel_congr (hR.mul_both h2 h2') rfl (by ac_rfl)⟩
  mul_right := fun {s t} z h => by
    obtain ⟨w, p, q, r, hT, h1, h2⟩ := h
    exact ⟨w, p * z, q * z, r * z, Tri.mul hT (Tri.const z),
      rel_congr (hR.mul_right z h1) (by ac_rfl) rfl,
      rel_congr (hR.mul_right z h2) rfl (by ac_rfl)⟩
  sup_le := fun {s t r0} h h' => by
    obtain ⟨w, p, q, r, hT, h1, h2⟩ := h
    obtain ⟨w', p', q', r', hT', h1', h2'⟩ := h'
    refine ⟨w * w', p * w' ⊔ p' * w, q * w' ⊔ q' * w, r * w' ⊔ r' * w,
      Tri.sup (Tri.mul hT (Tri.const w')) (Tri.mul hT' (Tri.const w)), ?_, ?_⟩
    · rw [hD s t (w * w')]
      exact hR.sup_both (rel_congr (hR.mul_right w' h1) (by ac_rfl) rfl)
        (rel_congr (hR.mul_right w h1') (by ac_rfl) rfl)
    · exact hR.sup_le (rel_congr (hR.mul_right w' h2) rfl (by ac_rfl))
        (rel_congr (hR.mul_right w h2') rfl (by ac_rfl))
  one_le x := Ext.of_rel hR a b (hR.one_le x)

/-- Idempotent analogue of Fritz, AV I, Lemma 6.4: if `s ≤ t` follows both after adjoining
`a ≤ b` and after adjoining `b ≤ a`, then `s * z ≤ t * z` already holds for some `z`. -/
theorem Ext.dichotomy (hD : SupMulDistrib A) (hR : RelAxioms R) {a b s t : A}
    (h1 : Ext R a b s t) (h2 : Ext R b a s t) : ∃ z, R (s * z) (t * z) := by
  obtain ⟨w1, p1, q1, r1, T1, h1a, h1b⟩ := h1
  obtain ⟨w2, p2, q2, r2, T2, h2a, h2b⟩ := h2
  have TP : Tri a b (p1 * w2) (q1 * w2) (r1 * w2) := Tri.mul T1 (Tri.const w2)
  have TQ : Tri a b (q2 * w1) (p2 * w1) (r2 * w1) := Tri.mul T2.swap (Tri.const w1)
  have hPa : R (s * (w1 * w2)) (p1 * w2) := rel_congr (hR.mul_right w2 h1a) (by ac_rfl) rfl
  have hPb : R (q1 * w2) (t * (w1 * w2)) := rel_congr (hR.mul_right w2 h1b) rfl (by ac_rfl)
  have hQb : R (s * (w1 * w2)) (p2 * w1) := rel_congr (hR.mul_right w1 h2a) (by ac_rfl) rfl
  have hQa : R (q2 * w1) (t * (w1 * w2)) := rel_congr (hR.mul_right w1 h2b) rfl (by ac_rfl)
  have eq1 : (r1 * w2) * (p2 * w1) ⊔ (r2 * w1) * (p1 * w2) = (r1 * w2) * (r2 * w1) :=
    Tri.phi hD TP TQ
  have eq2 : (r1 * w2) * (q2 * w1) ⊔ (r2 * w1) * (q1 * w2) = (r1 * w2) * (r2 * w1) :=
    Tri.phi' hD TP TQ
  refine ⟨(w1 * w2) * (r1 * w2 ⊔ r2 * w1), ?_⟩
  have step1 : R (s * ((w1 * w2) * (r1 * w2 ⊔ r2 * w1)))
      ((r1 * w2) * (p2 * w1) ⊔ (r2 * w1) * (p1 * w2)) := by
    have e : s * ((w1 * w2) * (r1 * w2 ⊔ r2 * w1)) =
        (r1 * w2) * (s * (w1 * w2)) ⊔ (r2 * w1) * (s * (w1 * w2)) := by
      rw [mul_sup_of hD (w1 * w2), mul_sup_of hD s]
      ac_rfl
    rw [e]
    exact hR.sup_both (hR.mul_left _ hQb) (hR.mul_left _ hPa)
  have step2 : R ((r1 * w2) * (q2 * w1) ⊔ (r2 * w1) * (q1 * w2))
      (t * ((w1 * w2) * (r1 * w2 ⊔ r2 * w1))) := by
    have e : t * ((w1 * w2) * (r1 * w2 ⊔ r2 * w1)) =
        (r1 * w2) * (t * (w1 * w2)) ⊔ (r2 * w1) * (t * (w1 * w2)) := by
      rw [mul_sup_of hD (w1 * w2), mul_sup_of hD t]
      ac_rfl
    rw [e]
    exact hR.sup_both (hR.mul_left _ hQa) (hR.mul_left _ hPb)
  rw [eq1, ← eq2] at step1
  exact hR.trans step1 step2

end Ext

/-! ## Zorn's lemma: a total extension avoiding a set of bad pairs

(Fritz, AV I, Thm. 6.6 and Prop. 6.5; Strassen 1988.) -/

section Zorn

variable {A : Type*} [CommMonoid A] [SemilatticeSup A] {R : A → A → Prop}

theorem exists_total_ext (hD : SupMulDistrib A) (hR : RelAxioms R) {u : A}
    (hu : IsPowerUnit R u) (Bad : A → A → Prop) (hBad : ∀ s t, Bad s t → ¬ R s t)
    (hcomb : ∀ s1 t1 s2 t2, Bad s1 t1 → Bad s2 t2 → ∃ s t, Bad s t ∧
      (∃ (n : ℕ) (w : A), R s (s1 ^ n * w) ∧ R (t1 ^ n * w) t) ∧
      (∃ (n : ℕ) (w : A), R s (s2 ^ n * w) ∧ R (t2 ^ n * w) t))
    (hasymp : ∀ s t, Bad s t → ∀ M : ℕ, ∃ k : ℕ, Bad (s ^ k) (t ^ k * u ^ M)) :
    ∃ R' : A → A → Prop, R ≤ R' ∧ RelAxioms R' ∧ (∀ a b, R' a b ∨ R' b a) ∧
      ∀ s t, Bad s t → ¬ R' s t := by
  let S : Set (A → A → Prop) :=
    {R' | R ≤ R' ∧ RelAxioms R' ∧ ∀ s t, Bad s t → ¬ R' s t}
  have hchain : ∀ c ⊆ S, IsChain (· ≤ ·) c → ∀ y ∈ c, ∃ ub ∈ S, ∀ z ∈ c, z ≤ ub := by
    intro c hcS hc y hy
    have hyS : y ∈ S := hcS hy
    refine ⟨fun s t => ∃ R' ∈ c, R' s t, ⟨?_, ?_, ?_⟩, fun z hz s t h => ⟨z, hz, h⟩⟩
    · intro s t h
      exact ⟨y, hy, hyS.1 s t h⟩
    · refine ⟨fun {s t} h => ⟨y, hy, hyS.2.1.of_le h⟩, ?_, ?_, ?_,
        fun x => ⟨y, hy, hyS.2.1.one_le x⟩⟩
      · rintro s t r ⟨R1, hR1, h1⟩ ⟨R2, hR2, h2⟩
        rcases hc.total hR1 hR2 with h12 | h21
        · exact ⟨R2, hR2, (hcS hR2).2.1.trans (h12 s t h1) h2⟩
        · exact ⟨R1, hR1, (hcS hR1).2.1.trans h1 (h21 t r h2)⟩
      · rintro s t z ⟨R1, hR1, h1⟩
        exact ⟨R1, hR1, (hcS hR1).2.1.mul_right z h1⟩
      · rintro s t r ⟨R1, hR1, h1⟩ ⟨R2, hR2, h2⟩
        rcases hc.total hR1 hR2 with h12 | h21
        · exact ⟨R2, hR2, (hcS hR2).2.1.sup_le (h12 s r h1) h2⟩
        · exact ⟨R1, hR1, (hcS hR1).2.1.sup_le h1 (h21 t r h2)⟩
    · rintro s t hb ⟨R1, hR1, h1⟩
      exact (hcS hR1).2.2 s t hb h1
  obtain ⟨Rs, -, hmax⟩ := zorn_le_nonempty₀ S hchain R ⟨le_rfl, hR, hBad⟩
  obtain ⟨hle, hRs, hBs⟩ := hmax.1
  refine ⟨Rs, hle, hRs, ?_, hBs⟩
  by_contra htot
  push Not at htot
  obtain ⟨a, b, hab, hba⟩ := htot
  have huRs : IsPowerUnit Rs u := fun x => (hu x).imp fun n hn => hle _ _ hn
  -- Each one-step extension must meet a bad pair, by maximality.
  have key : ∀ a' b' : A, ¬ Rs a' b' → ∃ s t, Bad s t ∧ Ext Rs a' b' s t := by
    intro a' b' hnot
    by_contra hno
    push Not at hno
    have hmem : Ext Rs a' b' ∈ S :=
      ⟨fun s t h => Ext.of_rel hRs a' b' (hle s t h), Ext.relAxioms hD hRs a' b',
        fun s t hb h => hno s t hb h⟩
    have hsub : Rs ≤ Ext Rs a' b' := fun s t h => Ext.of_rel hRs a' b' h
    exact hnot (hmax.2 hmem hsub a' b' (Ext.new hRs a' b'))
  obtain ⟨s1, t1, hb1, he1⟩ := key a b hab
  obtain ⟨s2, t2, hb2, he2⟩ := key b a hba
  obtain ⟨s, t, hb, ⟨n1, w1, hs1, ht1⟩, ⟨n2, w2, hs2, ht2⟩⟩ := hcomb s1 t1 s2 t2 hb1 hb2
  have hE1 := Ext.relAxioms hD hRs a b
  have hE2 := Ext.relAxioms hD hRs b a
  have he1' : Ext Rs a b s t :=
    hE1.trans (Ext.of_rel hRs a b (hle _ _ hs1))
      (hE1.trans (hE1.mul_right w1 (hE1.pow_both he1 n1)) (Ext.of_rel hRs a b (hle _ _ ht1)))
  have he2' : Ext Rs b a s t :=
    hE2.trans (Ext.of_rel hRs b a (hle _ _ hs2))
      (hE2.trans (hE2.mul_right w2 (hE2.pow_both he2 n2)) (Ext.of_rel hRs b a (hle _ _ ht2)))
  obtain ⟨z, hz⟩ := Ext.dichotomy hD hRs he1' he2'
  obtain ⟨M, hM⟩ := hRs.asymp_cancel huRs hz
  obtain ⟨k, hk⟩ := hasymp s t hb M
  exact hBs _ _ hk (hM k)

end Zorn

/-! ## The rate functional of a total relation

(Hölder-type construction; Fritz, AV I, Thm. 4.2 and Cor. 4.3, tropical case.) -/

section Rate

variable {A : Type*} [CommMonoid A] [SemilatticeSup A] {R : A → A → Prop} {u : A}

/-- `rate R u a = inf { k / n : n > 0, a ^ n ≤ u ^ k }`. -/
noncomputable def rate (R : A → A → Prop) (u a : A) : ℝ :=
  sInf {r : ℝ | ∃ n k : ℕ, 0 < n ∧ R (a ^ n) (u ^ k) ∧ r = (k : ℝ) / n}

/-- Standing hypotheses for the rate construction. -/
structure TotalSetup (R : A → A → Prop) (u : A) : Prop where
  rel : RelAxioms R
  unit : IsPowerUnit R u
  total : ∀ a b, R a b ∨ R b a
  nd : ∀ n k : ℕ, R (u ^ n) (u ^ k) → n ≤ k

omit [SemilatticeSup A] in
theorem rate_le {a : A} {n k : ℕ} (hn : 0 < n) (h : R (a ^ n) (u ^ k)) :
    rate R u a ≤ (k : ℝ) / n := by
  apply csInf_le
  · refine ⟨0, ?_⟩
    rintro r ⟨n', k', -, -, rfl⟩
    positivity
  · exact ⟨n, k, hn, h, rfl⟩

omit [SemilatticeSup A] in
theorem rate_set_nonempty (hu : IsPowerUnit R u) (a : A) :
    {r : ℝ | ∃ n k : ℕ, 0 < n ∧ R (a ^ n) (u ^ k) ∧ r = (k : ℝ) / n}.Nonempty := by
  obtain ⟨K, hK⟩ := hu a
  exact ⟨(K : ℝ) / ((1 : ℕ) : ℝ), 1, K, Nat.one_pos, by rwa [pow_one], rfl⟩

theorem le_rate (hR : RelAxioms R) (hu : IsPowerUnit R u)
    (hND : ∀ n k : ℕ, R (u ^ n) (u ^ k) → n ≤ k) {a : A} {n k : ℕ} (hn : 0 < n)
    (h : R (u ^ k) (a ^ n)) : (k : ℝ) / n ≤ rate R u a := by
  apply le_csInf (rate_set_nonempty hu a)
  rintro r ⟨n', k', hn', h', rfl⟩
  have h1 : R (u ^ (k * n')) (a ^ (n * n')) := by
    have := hR.pow_both h n'
    rwa [← pow_mul, ← pow_mul] at this
  have h2 : R (a ^ (n * n')) (u ^ (k' * n)) := by
    have := hR.pow_both h' n
    rwa [← pow_mul, ← pow_mul, Nat.mul_comm n' n] at this
  have h3 : k * n' ≤ k' * n := hND _ _ (hR.trans h1 h2)
  rw [div_le_div_iff₀ (by exact_mod_cast hn) (by exact_mod_cast hn')]
  exact_mod_cast h3

theorem bracket (hR : RelAxioms R) (hu : IsPowerUnit R u) (htot : ∀ a b, R a b ∨ R b a)
    (a : A) (n : ℕ) : ∃ k : ℕ, R (u ^ k) (a ^ n) ∧ R (a ^ n) (u ^ (k + 1)) := by
  classical
  have hex : ∃ j, R (a ^ n) (u ^ j) := hu (a ^ n)
  obtain ⟨j0, hj0, hmin⟩ : ∃ j0, R (a ^ n) (u ^ j0) ∧ ∀ m < j0, ¬ R (a ^ n) (u ^ m) :=
    ⟨Nat.find hex, Nat.find_spec hex, fun m hm => Nat.find_min hex hm⟩
  cases j0 with
  | zero =>
    exact ⟨0, rel_congr (hR.one_le (a ^ n)) (pow_zero u).symm rfl,
      hR.trans hj0 (hR.pow_le_pow u (Nat.zero_le 1))⟩
  | succ k =>
    refine ⟨k, ?_, hj0⟩
    rcases htot (a ^ n) (u ^ k) with h | h
    · exact absurd h (hmin k (Nat.lt_succ_self k))
    · exact h

theorem rate_nonneg (H : TotalSetup R u) (a : A) : 0 ≤ rate R u a := by
  have := le_rate H.rel H.unit H.nd (a := a) (n := 1) (k := 0) Nat.one_pos
    (rel_congr (H.rel.one_le (a ^ 1)) (pow_zero u).symm rfl)
  simpa using this

theorem rate_bracket (H : TotalSetup R u) (a : A) {n : ℕ} (hn : 0 < n) :
    ∃ k : ℕ, (k : ℝ) ≤ n * rate R u a ∧ n * rate R u a ≤ k + 1 ∧
      R (u ^ k) (a ^ n) ∧ R (a ^ n) (u ^ (k + 1)) := by
  obtain ⟨k, h1, h2⟩ := bracket H.rel H.unit H.total a n
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  refine ⟨k, ?_, ?_, h1, h2⟩
  · have := le_rate H.rel H.unit H.nd hn h1
    rw [div_le_iff₀' hn'] at this
    exact this
  · have := rate_le (R := R) hn h2
    rw [le_div_iff₀' hn'] at this
    push_cast at this
    exact this

theorem rate_mono (H : TotalSetup R u) {a b : A} (h : R a b) : rate R u a ≤ rate R u b := by
  apply le_csInf (rate_set_nonempty H.unit b)
  rintro r ⟨n, k, hn, hb, rfl⟩
  exact rate_le hn (H.rel.trans (H.rel.pow_both h n) hb)

theorem rate_mul (H : TotalSetup R u) (a b : A) :
    rate R u (a * b) = rate R u a + rate R u b := by
  have key : ∀ n : ℕ, 0 < n →
      (n : ℝ) * rate R u (a * b) ≤ n * (rate R u a + rate R u b) + 2 ∧
      (n : ℝ) * (rate R u a + rate R u b) ≤ n * rate R u (a * b) + 2 := by
    intro n hn
    obtain ⟨ka, ha1, ha2, hra1, hra2⟩ := rate_bracket H a hn
    obtain ⟨kb, hb1, hb2, hrb1, hrb2⟩ := rate_bracket H b hn
    have hlow : R (u ^ (ka + kb)) ((a * b) ^ n) := by
      rw [pow_add, mul_pow]
      exact H.rel.mul_both hra1 hrb1
    have hup : R ((a * b) ^ n) (u ^ ((ka + kb + 1) + 1)) := by
      have := H.rel.mul_both hra2 hrb2
      rw [← pow_add, ← mul_pow] at this
      exact H.rel.trans this (H.rel.pow_le_pow u (by omega))
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn
    have l1 := le_rate H.rel H.unit H.nd hn hlow
    have u1 := rate_le (R := R) hn hup
    rw [div_le_iff₀' hn'] at l1
    rw [le_div_iff₀' hn'] at u1
    push_cast at l1 u1
    constructor <;> nlinarith
  apply le_antisymm
  · exact lemmaA (c := 2) (fun n hn => (key n hn).1)
  · exact lemmaA (c := 2) (fun n hn => (key n hn).2)

theorem rate_sup (H : TotalSetup R u) (a b : A) :
    rate R u (a ⊔ b) = max (rate R u a) (rate R u b) := by
  rcases H.total a b with h | h
  · have e1 : rate R u (a ⊔ b) = rate R u b :=
      le_antisymm (rate_mono H (H.rel.sup_le h (H.rel.refl b)))
        (rate_mono H (H.rel.of_le le_sup_right))
    rw [e1, max_eq_right (rate_mono H h)]
  · have e1 : rate R u (a ⊔ b) = rate R u a :=
      le_antisymm (rate_mono H (H.rel.sup_le (H.rel.refl a) h))
        (rate_mono H (H.rel.of_le le_sup_left))
    rw [e1, max_eq_left (rate_mono H h)]

theorem rate_unit (H : TotalSetup R u) : rate R u u = 1 := by
  apply le_antisymm
  · have := rate_le (R := R) (u := u) (a := u) (n := 1) (k := 1) Nat.one_pos (H.rel.refl _)
    simpa using this
  · have := le_rate H.rel H.unit H.nd (a := u) (n := 1) (k := 1) Nat.one_pos (H.rel.refl _)
    simpa using this

theorem isPrice_rate (H : TotalSetup R u) : IsPrice R (rate R u) :=
  ⟨fun h => rate_mono H h, rate_mul H, rate_sup H⟩

theorem rel_of_rate_lt (H : TotalSetup R u) {a b : A} (h : rate R u a < rate R u b) :
    R a b := by
  rcases H.total a b with h' | h'
  · exact h'
  · exact absurd (rate_mono H h') (not_le.mpr h)

end Rate

/-! ## A real-number lemma used for the scaling step of Theorem E -/

theorem real_ratio {α β p q : ℝ} (hα : 0 ≤ α) (hβ : 0 ≤ β) (hq : 0 ≤ q)
    (h : ∀ n n' : ℕ, (n : ℝ) * α < n' * β → (n : ℝ) * p ≤ n' * q) : p * β ≤ q * α := by
  by_contra hcon
  push Not at hcon
  have hβpos : 0 < β := by
    rcases hβ.lt_or_eq with h' | h'
    · exact h'
    · exfalso
      rw [← h', mul_zero] at hcon
      have : 0 ≤ q * α := mul_nonneg hq hα
      linarith
  have hδ : 0 < p * β - q * α := by linarith
  obtain ⟨n, hn⟩ := exists_nat_gt (q * β / (p * β - q * α))
  rw [div_lt_iff₀ hδ] at hn
  have hfl := Nat.lt_floor_add_one ((n : ℝ) * α / β)
  have hfl2 := Nat.floor_le (div_nonneg (mul_nonneg (Nat.cast_nonneg n) hα) hβ)
  set m := ⌊(n : ℝ) * α / β⌋₊ with hm
  have h1 : (n : ℝ) * α < ((m + 1 : ℕ) : ℝ) * β := by
    push_cast
    rw [div_lt_iff₀ hβpos] at hfl
    linarith
  have h2 := h n (m + 1) h1
  push_cast at h2
  have h3 : (m : ℝ) * β ≤ n * α := by
    rw [le_div_iff₀ hβpos] at hfl2
    exact hfl2
  have h4 : (n : ℝ) * p * β ≤ ((m : ℝ) + 1) * q * β := by
    have := mul_le_mul_of_nonneg_right h2 hβpos.le
    linarith
  have h5 : ((m : ℝ) + 1) * q * β ≤ n * α * q + q * β := by
    have := mul_le_mul_of_nonneg_right h3 hq
    nlinarith
  nlinarith

/-! ## Theorem C -/

section Main

variable {A : Type*} [CommMonoid A] [SemilatticeSup A]

/-- **Theorem C (comparison).** -/
theorem theoremC (hD : SupMulDistrib A) {R : A → A → Prop} (hR : RelAxioms R) {u : A}
    (hu : IsPowerUnit R u) {x y : A} (h : ∀ v : A → ℝ, IsPrice R v → v x ≤ v y) (m : ℕ) :
    ∃ j : ℕ, 0 < j ∧ R (x ^ (m * j)) (y ^ (m * j) * u ^ j) := by
  by_contra hcon
  push Not at hcon
  let Bad : A → A → Prop := fun s t =>
    ∃ N K : ℕ, 0 < N ∧ m * K < N ∧ s = x ^ N ∧ t = y ^ N * u ^ K
  have hBad : ∀ s t, Bad s t → ¬ R s t := by
    rintro s t ⟨N, K, hN, hmK, rfl, rfl⟩ hst
    apply hcon N hN
    have h1 : R (x ^ (m * N)) ((y ^ N * u ^ K) ^ m) := by
      have := hR.pow_both hst m
      rwa [← pow_mul, Nat.mul_comm N m] at this
    have h2 : R ((y ^ N * u ^ K) ^ m) (y ^ (m * N) * u ^ N) := by
      rw [mul_pow, ← pow_mul, ← pow_mul, Nat.mul_comm N m]
      exact hR.mul_left _ (hR.pow_le_pow u (by rw [Nat.mul_comm]; exact hmK.le))
    exact hR.trans h1 h2
  have hcomb : ∀ s1 t1 s2 t2, Bad s1 t1 → Bad s2 t2 → ∃ s t, Bad s t ∧
      (∃ (n : ℕ) (w : A), R s (s1 ^ n * w) ∧ R (t1 ^ n * w) t) ∧
      (∃ (n : ℕ) (w : A), R s (s2 ^ n * w) ∧ R (t2 ^ n * w) t) := by
    rintro s1 t1 s2 t2 ⟨N1, K1, hN1, hK1, rfl, rfl⟩ ⟨N2, K2, hN2, hK2, rfl, rfl⟩
    refine ⟨x ^ (N1 * N2), y ^ (N1 * N2) * u ^ (max (K1 * N2) (K2 * N1)),
      ⟨N1 * N2, max (K1 * N2) (K2 * N1), Nat.mul_pos hN1 hN2, ?_, rfl, rfl⟩,
      ⟨N2, 1, ?_, ?_⟩, ⟨N1, 1, ?_, ?_⟩⟩
    · rcases max_choice (K1 * N2) (K2 * N1) with hmax | hmax <;> rw [hmax]
      · calc m * (K1 * N2) = (m * K1) * N2 := (Nat.mul_assoc _ _ _).symm
          _ < N1 * N2 := Nat.mul_lt_mul_of_pos_right hK1 hN2
      · calc m * (K2 * N1) = (m * K2) * N1 := (Nat.mul_assoc _ _ _).symm
          _ < N2 * N1 := Nat.mul_lt_mul_of_pos_right hK2 hN1
          _ = N1 * N2 := Nat.mul_comm _ _
    · rw [mul_one, ← pow_mul]; exact hR.refl _
    · rw [mul_one, mul_pow, ← pow_mul, ← pow_mul]
      exact hR.mul_left _ (hR.pow_le_pow u (le_max_left _ _))
    · rw [mul_one, ← pow_mul, Nat.mul_comm N2 N1]; exact hR.refl _
    · rw [mul_one, mul_pow, ← pow_mul, ← pow_mul, Nat.mul_comm N2 N1]
      exact hR.mul_left _ (hR.pow_le_pow u (le_max_right _ _))
  have hasymp : ∀ s t, Bad s t → ∀ M : ℕ, ∃ k : ℕ, Bad (s ^ k) (t ^ k * u ^ M) := by
    rintro s t ⟨N, K, hN, hK, rfl, rfl⟩ M
    refine ⟨m * M + 1, N * (m * M + 1), K * (m * M + 1) + M,
      Nat.mul_pos hN (Nat.succ_pos _), ?_, ?_, ?_⟩
    · have h1 : m * K + 1 ≤ N := hK
      have h2 : (m * K + 1) * (m * M + 1) ≤ N * (m * M + 1) := Nat.mul_le_mul_right _ h1
      nlinarith
    · rw [← pow_mul]
    · rw [mul_pow, ← pow_mul, ← pow_mul, pow_add, mul_assoc]
  obtain ⟨Rs, hle, hRs, htot, hBs⟩ := exists_total_ext hD hR hu Bad hBad hcomb hasymp
  have huRs : IsPowerUnit Rs u := fun a => (hu a).imp fun n hn => hle _ _ hn
  have hND : ∀ n k : ℕ, Rs (u ^ n) (u ^ k) → n ≤ k := by
    intro n k hnk
    by_contra hlt
    push Not at hlt
    have hall := hRs.all_le_of_degenerate huRs hlt hnk
    exact hBs (x ^ (m * k + 1)) (y ^ (m * k + 1) * u ^ k)
      ⟨m * k + 1, k, Nat.succ_pos _, Nat.lt_succ_self _, rfl, rfl⟩
      (hRs.trans (hall _) (rel_congr (hRs.le_mul (u ^ k) (y ^ (m * k + 1))) rfl (mul_comm _ _)))
  have H : TotalSetup Rs u := ⟨hRs, huRs, htot, hND⟩
  have hP := isPrice_rate H
  have hPR : IsPrice R (rate Rs u) :=
    ⟨fun hxy => hP.mono (hle _ _ hxy), hP.map_mul, hP.map_sup⟩
  have hxy := h _ hPR
  have hnot : ¬ Rs (x ^ (m + 1)) (y ^ (m + 1) * u ^ 1) :=
    hBs _ _ ⟨m + 1, 1, Nat.succ_pos _, by omega, rfl, rfl⟩
  have hrel : Rs (y ^ (m + 1) * u ^ 1) (x ^ (m + 1)) := (htot _ _).resolve_left hnot
  have h3 := hP.mono hrel
  rw [hP.map_mul, hP.map_pow, hP.map_pow, hP.map_pow, rate_unit H] at h3
  push_cast at h3
  have h4 : ((m : ℝ) + 1) * rate Rs u x ≤ ((m : ℝ) + 1) * rate Rs u y :=
    mul_le_mul_of_nonneg_left hxy (by positivity)
  linarith

/-! ## Theorem E -/

/-- **Theorem E (extension with constraints).** -/
theorem theoremE (hD : SupMulDistrib A) {R : A → A → Prop} (hR : RelAxioms R) {u : A}
    (hu : IsPowerUnit R u) (L U : A → ℝ → Prop) (hL1 : L 1 0)
    (hLU : ∀ x p, L x p → U x p)
    (hLmul : ∀ x y p q, L x p → L y q → L (x * y) (p + q))
    (hUmul : ∀ x y p q, U x p → U y q → U (x * y) (p + q))
    (hUsup : ∀ x y p q, U x p → U y q → U (x ⊔ y) (max p q))
    (hUu : ∃ c : ℝ, U u c)
    (hcons : ∀ x y p q, L x p → U y q → R x y → p ≤ q) :
    ∃ v : A → ℝ, IsPrice R v ∧ (∀ x p, L x p → v x = p) ∧ (∀ x p, U x p → v x ≤ p) := by
  obtain ⟨c, hc⟩ := hUu
  have hU1 : U 1 0 := hLU 1 0 hL1
  have hUnn : ∀ y q, U y q → 0 ≤ q := fun y q hy => hcons 1 y 0 q hL1 hy (hR.one_le y)
  have hLpow : ∀ x p, L x p → ∀ n : ℕ, L (x ^ n) (n * p) := by
    intro x p hx n
    induction n with
    | zero => simpa using hL1
    | succ n ih =>
      have := hLmul _ _ _ _ ih hx
      rw [← pow_succ] at this
      convert this using 1
      push_cast
      ring
  have hUpow : ∀ y q, U y q → ∀ n : ℕ, U (y ^ n) (n * q) := by
    intro y q hy n
    induction n with
    | zero => simpa using hU1
    | succ n ih =>
      have := hUmul _ _ _ _ ih hy
      rw [← pow_succ] at this
      convert this using 1
      push_cast
      ring
  by_cases hzero : ∀ x p, L x p → p = 0
  · refine ⟨fun _ => 0, ⟨fun _ => le_rfl, fun _ _ => by simp, fun _ _ => by simp⟩,
      fun x p hx => (hzero x p hx).symm, fun x p hx => hUnn x p hx⟩
  push Not at hzero
  obtain ⟨x0, p0, hx0, hp0⟩ := hzero
  have hp0pos : 0 < p0 := lt_of_le_of_ne (hUnn _ _ (hLU _ _ hx0)) (Ne.symm hp0)
  let Bad : A → A → Prop := fun s t => ∃ p q, L s p ∧ U t q ∧ q < p
  have hBad : ∀ s t, Bad s t → ¬ R s t := by
    rintro s t ⟨p, q, hs, ht, hqp⟩ hst
    exact absurd (hcons s t p q hs ht hst) (not_le.mpr hqp)
  have hcomb : ∀ s1 t1 s2 t2, Bad s1 t1 → Bad s2 t2 → ∃ s t, Bad s t ∧
      (∃ (n : ℕ) (w : A), R s (s1 ^ n * w) ∧ R (t1 ^ n * w) t) ∧
      (∃ (n : ℕ) (w : A), R s (s2 ^ n * w) ∧ R (t2 ^ n * w) t) := by
    rintro s1 t1 s2 t2 ⟨p1, q1, hs1, ht1, h1⟩ ⟨p2, q2, hs2, ht2, h2⟩
    refine ⟨s1 * s2, t1 * s2 ⊔ s1 * t2,
      ⟨p1 + p2, max (q1 + p2) (p1 + q2), hLmul _ _ _ _ hs1 hs2,
        hUsup _ _ _ _ (hUmul _ _ _ _ ht1 (hLU _ _ hs2)) (hUmul _ _ _ _ (hLU _ _ hs1) ht2),
        max_lt (by linarith) (by linarith)⟩,
      ⟨1, s2, ?_, ?_⟩, ⟨1, s1, ?_, ?_⟩⟩
    · rw [pow_one]; exact hR.refl _
    · rw [pow_one]; exact hR.of_le le_sup_left
    · rw [pow_one, mul_comm s2 s1]; exact hR.refl _
    · rw [pow_one, mul_comm t2 s1]; exact hR.of_le le_sup_right
  have hasymp : ∀ s t, Bad s t → ∀ M : ℕ, ∃ k : ℕ, Bad (s ^ k) (t ^ k * u ^ M) := by
    rintro s t ⟨p, q, hs, ht, hqp⟩ M
    have hpq : 0 < p - q := sub_pos.mpr hqp
    obtain ⟨k, hk⟩ := exists_nat_gt (M * c / (p - q))
    rw [div_lt_iff₀ hpq] at hk
    refine ⟨k, k * p, k * q + M * c, hLpow s p hs k,
      hUmul _ _ _ _ (hUpow t q ht k) (hUpow u c hc M), ?_⟩
    nlinarith
  obtain ⟨Rs, hle, hRs, htot, hBs⟩ := exists_total_ext hD hR hu Bad hBad hcomb hasymp
  have huRs : IsPowerUnit Rs u := fun a => (hu a).imp fun n hn => hle _ _ hn
  have hconsRs : ∀ x y p q, L x p → U y q → Rs x y → p ≤ q := by
    intro x y p q hx hy hxy
    by_contra hlt
    push Not at hlt
    exact hBs x y ⟨p, q, hx, hy, hlt⟩ hxy
  have hND : ∀ n k : ℕ, Rs (u ^ n) (u ^ k) → n ≤ k := by
    intro n k hnk
    by_contra hlt
    push Not at hlt
    have hall := hRs.all_le_of_degenerate huRs hlt hnk
    have : p0 ≤ 0 := lemmaA (c := (k : ℝ) * c) (fun N _ => by
      have := hconsRs _ _ _ _ (hLpow x0 p0 hx0 N) (hUpow u c hc k) (hall _)
      linarith)
    linarith
  have H : TotalSetup Rs u := ⟨hRs, huRs, htot, hND⟩
  have hP := isPrice_rate H
  have hnn : ∀ a, 0 ≤ rate Rs u a := rate_nonneg H
  have hKey : ∀ x p y q, L x p → U y q → p * rate Rs u y ≤ q * rate Rs u x := by
    intro x p y q hx hy
    apply real_ratio (hnn x) (hnn y) (hUnn y q hy)
    intro n n' hlt
    have hrel : Rs (x ^ n) (y ^ n') := by
      apply rel_of_rate_lt H
      rw [hP.map_pow, hP.map_pow]
      exact hlt
    exact hconsRs _ _ _ _ (hLpow x p hx n) (hUpow y q hy n') hrel
  have hρ0 : 0 < rate Rs u x0 := by
    have h1 := hKey x0 p0 u c hx0 hc
    rw [rate_unit H, mul_one] at h1
    rcases (hnn x0).lt_or_eq with h2 | h2
    · exact h2
    · rw [← h2, mul_zero] at h1
      linarith
  have hK : 0 ≤ p0 / rate Rs u x0 := div_nonneg hp0pos.le hρ0.le
  refine ⟨fun a => p0 / rate Rs u x0 * rate Rs u a, ⟨?_, ?_, ?_⟩, ?_, ?_⟩
  · intro a b hab
    exact mul_le_mul_of_nonneg_left (hP.mono (hle _ _ hab)) hK
  · intro a b
    rw [hP.map_mul]
    ring
  · intro a b
    rw [hP.map_sup, mul_max_of_nonneg _ _ hK]
  · intro x p hx
    dsimp only
    have h1 := hKey x p x0 p0 hx (hLU _ _ hx0)
    have h2 := hKey x0 p0 x p hx0 (hLU _ _ hx)
    rw [div_mul_eq_mul_div, div_eq_iff hρ0.ne']
    linarith
  · intro y q hy
    dsimp only
    have h1 := hKey x0 p0 y q hx0 hy
    rw [div_mul_eq_mul_div, div_le_iff₀ hρ0]
    linarith

/-! ## Theorem I -/

/-- **Theorem I (extension along a map).** -/
theorem theoremI {B : Type*} [CommMonoid B] [SemilatticeSup B] (hD : SupMulDistrib A)
    {R : A → A → Prop} (hR : RelAxioms R) {S : B → B → Prop} {v : B → ℝ}
    (hv : IsPrice S v) (f : B →* A) (hf : ∀ x y, f (x ⊔ y) = f x ⊔ f y)
    (hRS : ∀ x y, R (f x) (f y) → S x y) {u' : B} (hu' : IsPowerUnit R (f u')) :
    ∃ w : A → ℝ, IsPrice R w ∧ ∀ x, w (f x) = v x := by
  let L : A → ℝ → Prop := fun z p => ∃ x, z = f x ∧ p = v x
  have hmul : ∀ z z' p p', L z p → L z' p' → L (z * z') (p + p') := by
    rintro _ _ _ _ ⟨x, rfl, rfl⟩ ⟨y, rfl, rfl⟩
    exact ⟨x * y, (f.map_mul x y).symm, (hv.map_mul x y).symm⟩
  obtain ⟨w, hw, hwL, -⟩ := theoremE hD hR hu' L L
    ⟨1, f.map_one.symm, hv.map_one.symm⟩
    (fun _ _ h => h) hmul hmul
    (by
      rintro _ _ _ _ ⟨x, rfl, rfl⟩ ⟨y, rfl, rfl⟩
      exact ⟨x ⊔ y, (hf x y).symm, (hv.map_sup x y).symm⟩)
    ⟨v u', u', rfl, rfl⟩
    (by
      rintro _ _ _ _ ⟨x, rfl, rfl⟩ ⟨y, rfl, rfl⟩ hxy
      exact hv.mono (hRS x y hxy))
  exact ⟨w, hw, fun x => hwL (f x) (v x) ⟨x, rfl, rfl⟩⟩

end Main

/-! ## Unbundled forms

The same three theorems with every hypothesis written out exactly as listed in `SPEC.md`
(no packaging structures); each is a one-line corollary of the packaged version. -/

section Unbundled

variable {A : Type*} [CommMonoid A] [SemilatticeSup A]

theorem theoremC_unbundled (hD : ∀ a b c : A, (a ⊔ b) * c = a * c ⊔ b * c)
    (R : A → A → Prop) (R1 : ∀ x y : A, x ≤ y → R x y)
    (R2 : ∀ x y z : A, R x y → R y z → R x z) (R3 : ∀ x y z : A, R x y → R (x * z) (y * z))
    (R4 : ∀ x y z : A, R x z → R y z → R (x ⊔ y) z) (R5 : ∀ x : A, R 1 x)
    (u : A) (hu : ∀ x : A, ∃ n : ℕ, R x (u ^ n)) (x y : A)
    (h : ∀ v : A → ℝ, (∀ a b, R a b → v a ≤ v b) → (∀ a b, v (a * b) = v a + v b) →
      (∀ a b, v (a ⊔ b) = max (v a) (v b)) → v x ≤ v y) (m : ℕ) :
    ∃ j : ℕ, 0 < j ∧ R (x ^ (m * j)) (y ^ (m * j) * u ^ j) :=
  theoremC hD ⟨fun h => R1 _ _ h, fun h h' => R2 _ _ _ h h', fun z h => R3 _ _ z h,
      fun h h' => R4 _ _ _ h h', R5⟩ hu
    (fun v hv => h v (fun _ _ hab => hv.mono hab) hv.map_mul hv.map_sup) m

theorem theoremE_unbundled (hD : ∀ a b c : A, (a ⊔ b) * c = a * c ⊔ b * c)
    (R : A → A → Prop) (R1 : ∀ x y : A, x ≤ y → R x y)
    (R2 : ∀ x y z : A, R x y → R y z → R x z) (R3 : ∀ x y z : A, R x y → R (x * z) (y * z))
    (R4 : ∀ x y z : A, R x z → R y z → R (x ⊔ y) z) (R5 : ∀ x : A, R 1 x)
    (u : A) (hu : ∀ x : A, ∃ n : ℕ, R x (u ^ n)) (L U : A → ℝ → Prop) (hL1 : L 1 0)
    (hLU : ∀ x p, L x p → U x p)
    (hLmul : ∀ x y p q, L x p → L y q → L (x * y) (p + q))
    (hUmul : ∀ x y p q, U x p → U y q → U (x * y) (p + q))
    (hUsup : ∀ x y p q, U x p → U y q → U (x ⊔ y) (max p q))
    (hUu : ∃ c : ℝ, U u c)
    (hcons : ∀ x y p q, L x p → U y q → R x y → p ≤ q) :
    ∃ v : A → ℝ, ((∀ a b, R a b → v a ≤ v b) ∧ (∀ a b, v (a * b) = v a + v b) ∧
      (∀ a b, v (a ⊔ b) = max (v a) (v b))) ∧
      (∀ x p, L x p → v x = p) ∧ (∀ x p, U x p → v x ≤ p) := by
  obtain ⟨v, hv, hL, hU⟩ := theoremE hD ⟨fun h => R1 _ _ h, fun h h' => R2 _ _ _ h h',
    fun z h => R3 _ _ z h, fun h h' => R4 _ _ _ h h', R5⟩ hu L U hL1 hLU hLmul hUmul hUsup
    hUu hcons
  exact ⟨v, ⟨fun _ _ hab => hv.mono hab, hv.map_mul, hv.map_sup⟩, hL, hU⟩

theorem theoremI_unbundled {B : Type*} [CommMonoid B] [SemilatticeSup B]
    (hD : ∀ a b c : A, (a ⊔ b) * c = a * c ⊔ b * c)
    (R : A → A → Prop) (R1 : ∀ x y : A, x ≤ y → R x y)
    (R2 : ∀ x y z : A, R x y → R y z → R x z) (R3 : ∀ x y z : A, R x y → R (x * z) (y * z))
    (R4 : ∀ x y z : A, R x z → R y z → R (x ⊔ y) z) (R5 : ∀ x : A, R 1 x)
    (S : B → B → Prop) (v : B → ℝ) (hv1 : ∀ x y, S x y → v x ≤ v y)
    (hv2 : ∀ x y, v (x * y) = v x + v y) (hv3 : ∀ x y, v (x ⊔ y) = max (v x) (v y))
    (f : B →* A) (hf : ∀ x y, f (x ⊔ y) = f x ⊔ f y)
    (hRS : ∀ x y, R (f x) (f y) → S x y) (u' : B) (hu' : ∀ x : A, ∃ n : ℕ, R x (f u' ^ n)) :
    ∃ w : A → ℝ, ((∀ a b, R a b → w a ≤ w b) ∧ (∀ a b, w (a * b) = w a + w b) ∧
      (∀ a b, w (a ⊔ b) = max (w a) (w b))) ∧ ∀ x, w (f x) = v x := by
  obtain ⟨w, hw, hwf⟩ := theoremI hD ⟨fun h => R1 _ _ h, fun h h' => R2 _ _ _ h h',
    fun z h => R3 _ _ z h, fun h h' => R4 _ _ _ h h', R5⟩
    (⟨fun h => hv1 _ _ h, hv2, hv3⟩ : IsPrice S v) f hf hRS hu'
  exact ⟨w, ⟨fun _ _ hab => hw.mono hab, hw.map_mul, hw.map_sup⟩, hwf⟩

end Unbundled

end CleanRoom.Tropical

#print axioms CleanRoom.Tropical.lemmaA
#print axioms CleanRoom.Tropical.theoremC
#print axioms CleanRoom.Tropical.theoremE
#print axioms CleanRoom.Tropical.theoremI
#print axioms CleanRoom.Tropical.theoremC_unbundled
#print axioms CleanRoom.Tropical.theoremE_unbundled
#print axioms CleanRoom.Tropical.theoremI_unbundled

/-! ## Comparison bridge: OpenAI's four tropical statements from the clean-room proofs

Each theorem's statement is literally `type_of%` of the **[OpenAI]** declaration
(`Tensor/Tropical/Separation.lean`), so the match is checked by Lean. The proofs call only
the clean-room theorems above, which were written without access to OpenAI's file
(see `cleanroom-tropical-20261224/SPEC.md` and `NOTES.md`). OpenAI's definitions enter only
through the statements. -/

namespace CleanRoom.Bridge

theorem oai_iterates :
    type_of% @OAI.NumberTheory.Transcendence.Tensor.Tropical.Compatible.iterates := by
  intro A _ _ R u x y hD hR hu h m
  exact CleanRoom.Tropical.theoremC_unbundled hD.sup_mul R (fun _ _ g => hR.of_le g)
    (fun _ _ _ g g' => hR.trans g g') (fun _ _ z g => hR.mul_right z g)
    (fun _ _ _ g g' => hR.sup_le g g') hR.one_le u hu x y
    (fun v h1 h2 h3 => h v ⟨fun g => h1 _ _ g, h2, h3⟩) m

theorem oai_extend :
    type_of% @OAI.NumberTheory.Transcendence.Tensor.Tropical.Compatible.extend := by
  intro A _ _ R u L U c hD hR hu hc hC hcons
  obtain ⟨v, ⟨h1, h2, h3⟩, hL, hU⟩ := CleanRoom.Tropical.theoremE_unbundled hD.sup_mul R
    (fun _ _ g => hR.of_le g) (fun _ _ _ g g' => hR.trans g g')
    (fun _ _ z g => hR.mul_right z g) (fun _ _ _ g g' => hR.sup_le g g') hR.one_le u hu L U
    hC.one (fun _ _ g => hC.upper g) (fun _ _ _ _ g g' => hC.mul g g')
    (fun _ _ _ _ g g' => hC.mul_upper g g') (fun _ _ _ _ g g' => hC.sup g g') ⟨c, hc⟩
    (fun _ _ _ _ g g' g'' => hcons g g' g'')
  exact ⟨v, ⟨fun g => h1 _ _ g, h2, h3⟩, hL, hU⟩

theorem oai_extend_image :
    type_of% @OAI.NumberTheory.Transcendence.Tensor.Tropical.Compatible.extend_image := by
  intro A _ _ R B _ _ S v hD hR hv f hf href u hu
  obtain ⟨w, ⟨h1, h2, h3⟩, hwf⟩ := CleanRoom.Tropical.theoremI_unbundled hD.sup_mul R
    (fun _ _ g => hR.of_le g) (fun _ _ _ g g' => hR.trans g g')
    (fun _ _ z g => hR.mul_right z g) (fun _ _ _ g g' => hR.sup_le g g') hR.one_le S v
    (fun _ _ g => hv.mono g) hv.mul hv.sup f hf href u hu
  exact ⟨w, ⟨fun g => h1 _ _ g, h2, h3⟩, hwf⟩

theorem oai_le_of_amortized :
    type_of% @OAI.NumberTheory.Transcendence.Tensor.Tropical.le_of_amortized := by
  intro x y c h
  exact CleanRoom.Tropical.lemmaA h

end CleanRoom.Bridge

#check @CleanRoom.Bridge.oai_iterates
#check @CleanRoom.Bridge.oai_extend
#check @CleanRoom.Bridge.oai_extend_image
#check @CleanRoom.Bridge.oai_le_of_amortized
#print axioms CleanRoom.Bridge.oai_iterates
#print axioms CleanRoom.Bridge.oai_extend
#print axioms CleanRoom.Bridge.oai_extend_image
#print axioms CleanRoom.Bridge.oai_le_of_amortized
