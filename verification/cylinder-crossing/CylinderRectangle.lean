import CylinderCut

/-!
# The crossing test on rectangles of every dyadic width

Restrict the second and fourth letters to the same subalphabet.
Choose the direction of contraction separately for each summand.
-/
noncomputable section
open Finset Filter
open OAI.NumberTheory.Transcendence.Tensor.Diagonal.Crossing
open scoped Classical

namespace FieldTarget.CylinderTest
open AxisTables


variable {w k r : ℕ}

abbrev Rect (w k : ℕ) := Label w × Label k

def rows (t : Term w) (k : ℕ) := min (2^(2*t.v)) (2^(2*(t.u+k)) : ℕ)

def Covers (t : Fin r → Term w) : Prop :=
  ∀ k ≤ w, 2^(w+k) < 2 * ∑ j, rows (t j) k

def Ports (t : Term w) (e : Label k → Label w) (K : Type) : Prop :=
  ∃ W : K → Rect w k → ℤ, (∀ a x, |W a x| ≤ 2^w) ∧
    ∀ f : Rect w k → ℤ, (∀ a, ∑ x, f x * W a x = 0) →
    ∀ q : Rect w k, ∑ x, f x * t.contract x.1 (e x.2) q.1 (e q.2) = 0

theorem across (t : Term w) (ht : Binary t) (e : Label k → Label w) :
    Ports t e (Pair t.v) := by
  refine ⟨fun a x => CylinderShop.top t x.1 (e x.2) a.1 a.2,
    fun a x => CylinderShop.small_top ht _ _ _ _,?_⟩
  intro f hf q
  simp only [CylinderShop.trace_split,mul_sum]
  rw [sum_comm]
  apply sum_eq_zero
  intro a _
  simp_rw [← mul_assoc]
  rw [← sum_mul,hf a,zero_mul]

theorem along (t : Term w) (ht : Binary t) (e : Label k → Label w) :
    Ports t e (Pair k × Pair t.u) := by
  let W (p : Pair k × Pair t.u) (x : Rect w k) :=
    if x.2 = p.1.1 then
      CylinderShop.top (CylinderShop.flip t) x.1 (e p.1.2) p.2.1 p.2.2 else 0
  refine ⟨W,fun p x => ?_,?_⟩
  · dsimp only [W]
    split
    · exact CylinderShop.small_top (CylinderShop.flip_binary ht) _ _ _ _
    · simp
  intro f hf q
  rw [Fintype.sum_prod_type,sum_comm]
  apply sum_eq_zero
  intro b _
  simp_rw [← CylinderShop.flip_eq t _ (e b) q.1 (e q.2),CylinderShop.trace_split,mul_sum]
  rw [sum_comm]
  apply sum_eq_zero
  intro a _
  simp_rw [← mul_assoc]
  rw [← sum_mul]
  have h := hf ((b,q.2),a)
  rw [Fintype.sum_prod_type] at h
  simp only [W, mul_ite, mul_zero, sum_ite_eq', mem_univ, ite_true] at h
  rw [h,zero_mul]

theorem reindex {t : Term w} {e : Label k → Label w} {K : Type} [Fintype K]
    {m : ℕ} (h : Ports t e K) (hm : Fintype.card K = m) : Ports t e (Fin m) := by
  obtain ⟨W,hW,kill⟩ := h
  let eq := Fintype.equivFinOfCardEq hm
  refine ⟨fun a => W (eq.symm a),fun a => hW _,fun f hf => kill f ?_⟩
  exact fun a => by simpa using hf (eq a)

theorem cheaper (t : Term w) (ht : Binary t) (e : Label k → Label w) :
    Ports t e (Fin (rows t k)) := by
  unfold rows
  rcases le_total (2^(2*t.v) : ℕ) (2^(2*(t.u+k))) with h|h
  · rw [min_eq_left h]
    exact reindex (across t ht e) (card_pair _)
  · rw [min_eq_right h]
    apply reindex (along t ht e)
    rw [Fintype.card_prod,card_pair,card_pair,← pow_add]
    congr 1
    omega

theorem place {I : Type} [Fintype I] (a : I → Quad w) (inj : Function.Injective a)
    (f : I → ℤ) (hf : ∀ x, |f x| ≤ 2^(6*w)) :
    ∃ g : Quad w → ℤ, (∀ y, |g y| ≤ 2^(6*w)) ∧
      ∀ Y : Quad w → ℤ, ∑ y, g y * Y y = ∑ x, f x * Y (a x) := by
  refine ⟨fun y => ∑ x, if a x = y then f x else 0, fun y => ?_,fun Y => ?_⟩
  · by_cases h : ∃ x, a x = y
    · obtain ⟨x,rfl⟩ := h
      simpa only [inj.eq_iff, sum_ite_eq', mem_univ, ite_true] using hf x
    · push Not at h
      simp [h]
  · simp only [sum_mul,ite_mul,zero_mul]
    rw [sum_comm]
    simp

theorem rectangle (hw : 0 < w) (hk : k ≤ w) (t : Fin r → Term w)
    (ht : ∀ j, Binary (t j)) (low : 2 * ∑ j, rows (t j) k ≤ 2^(w+k)) :
    Separates 6 t := by
  let e : Label k → Label w := Fin.castLE (Nat.pow_le_pow_right (by decide) hk)
  have inj : Function.Injective e := by
    intro a b h
    exact Fin.ext (congrArg (fun z : Label w => z.val) h)
  choose W bound kill using fun j => cheaper (t j) (ht j) e
  let K := (j : Fin r) × Fin (rows (t j) k)
  have cards : Fintype.card (Rect w k) = 2^(w+k) := by simp [Rect,Label,pow_add]
  have size : Fintype.card (Rect w k) ≤ 2^(2*w) := by
    rw [cards]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  have eq : 2 * Fintype.card K ≤ Fintype.card (Rect w k) := by
    rw [cards,Fintype.card_sigma]
    simpa only [Fintype.card_fin] using low
  obtain ⟨f,hf,ker,q,hq⟩ := kernel hw size (fun p : K => W p.1 p.2)
    (fun p => bound _ _) eq
  let a (x : Rect w k) : Quad w := ((x.1,e x.2),(q.1,e q.2))
  have ha : Function.Injective a := by
    intro x y h
    exact Prod.ext (congrArg (fun z => z.1.1) h) (inj (congrArg (fun z => z.1.2) h))
  obtain ⟨g,hg,applyg⟩ := place a ha f hf
  refine ⟨g,hg,fun j => ?_,?_⟩
  · rw [applyg]
    exact kill j f (fun p => ker ⟨j,p⟩) q
  · rw [applyg]
    simpa only [a, target, inj.eq_iff, ← Prod.ext_iff, mul_ite, mul_one, mul_zero,
      sum_ite_eq', mem_univ, ite_true] using hq

theorem of_missing_scale (hw : 0 < w) (t : Fin r → Term w) (ht : ∀ j, Binary (t j))
    (h : ¬ Covers t) : Separates 6 t := by
  unfold Covers at h
  push Not at h
  obtain ⟨k,hk,low⟩ := h
  exact rectangle hw hk t ht low

end FieldTarget.CylinderTest
end

#print axioms FieldTarget.CylinderTest.across
#print axioms FieldTarget.CylinderTest.along
#print axioms FieldTarget.CylinderTest.cheaper
#print axioms FieldTarget.CylinderTest.place
#print axioms FieldTarget.CylinderTest.rectangle
#print axioms FieldTarget.CylinderTest.of_missing_scale
