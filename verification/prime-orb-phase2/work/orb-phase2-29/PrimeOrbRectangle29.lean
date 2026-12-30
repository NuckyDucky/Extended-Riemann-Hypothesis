import DirectProbe
import PrimeOrbBox29

/-!
# Restricted integer tests for four-site contractions

The two ways of contracting and their reflection are adapted from the
cylinder-crossing project, CylinderCut, CylinderRectangle and CylinderScale.
The height, row selection, equation count and surviving tests are treated here.
The table format is OpenAI math, Tensor/Diagonal/PatchCrossing,
revision 0a7d702ba75db81ba09de7600adeefcd637588c1, Apache-2.0.
-/

noncomputable section
open Finset Filter FieldTarget FieldTarget.CylinderTest FieldTarget.AxisTables
open OAI.NumberTheory.Transcendence.Tensor.Diagonal.Crossing
open scoped Classical
namespace PrimeOrb.Rectangle

set_option linter.concreteInstances false
set_option maxHeartbeats 1200000
set_option maxRecDepth 6000

variable {w k r B C : ℕ}

abbrev Rect (w k : ℕ) := Label w × Label k

def Faces (B : ℕ) (t : Term w) : Prop :=
  (∀ x i a, |t.t₁ x i a| ≤ 2^B) ∧ (∀ x i a, |t.t₂ x i a| ≤ 2^B) ∧
  (∀ x i a, |t.t₃ x i a| ≤ 2^B) ∧ (∀ x i a, |t.t₄ x i a| ≤ 2^B)

theorem bits {t : Term w} (h : Binary t) : Faces 0 t := by
  simpa only [Faces,Binary,pow_zero] using h

theorem reverse_faces {t : Term w} (h : Faces B t) : Faces B (CylinderShop.flip t) :=
  ⟨fun x i j => h.1 x j i, fun x i j => h.2.2.2 x j i,
    fun x i j => h.2.2.1 x j i, fun x i j => h.2.1 x j i⟩

theorem bound_top {t : Term w} (h : Faces B t) (a b : Label w) (i j : Label t.v) :
    |CylinderShop.top t a b i j| ≤ 2^(w + 2*B) := by
  rw [CylinderShop.top, Matrix.mul_apply]
  apply (abs_sum_le_sum_abs ..).trans
  calc
    _ ≤ ∑ _ : Label t.u, (2:ℤ)^B * 2^B := by
      refine sum_le_sum (fun l _ => ?_)
      rw [abs_mul]
      exact mul_le_mul (h.2.1 b l i) (h.1 a l j) (abs_nonneg _) (by positivity)
    _ = 2^(t.u + 2*B) := by simp [Label, two_mul, pow_add]
    _ ≤ _ := pow_le_pow_right₀ (by decide)
      (Nat.add_le_add_right ((Nat.le_add_right _ _).trans t.width) _)

def rows (t : Term w) (k : ℕ) := min (2^(2*t.v)) (2^(2*(t.u+k)) : ℕ)

def Ports (B : ℕ) (t : Term w) (e : Label k → Label w) (K : Type) : Prop :=
  ∃ W : K → Rect w k → ℤ, (∀ a x, |W a x| ≤ 2^(w + 2*B)) ∧
    ∀ f : Rect w k → ℤ, (∀ a, ∑ x, f x * W a x = 0) →
    ∀ q : Rect w k, ∑ x, f x * t.contract x.1 (e x.2) q.1 (e q.2) = 0

theorem across (t : Term w) (ht : Faces B t) (e : Label k → Label w) :
    Ports B t e (Pair t.v) := by
  refine ⟨fun a x => CylinderShop.top t x.1 (e x.2) a.1 a.2,
    fun a x => bound_top ht _ _ _ _,?_⟩
  intro f hf q
  simp only [CylinderShop.trace_split,mul_sum]
  rw [sum_comm]
  apply sum_eq_zero
  intro a _
  simp_rw [← mul_assoc]
  rw [← sum_mul,hf a,zero_mul]

theorem along (t : Term w) (ht : Faces B t) (e : Label k → Label w) :
    Ports B t e (Pair k × Pair t.u) := by
  let W (p : Pair k × Pair t.u) (x : Rect w k) :=
    if x.2 = p.1.1 then
      CylinderShop.top (CylinderShop.flip t) x.1 (e p.1.2) p.2.1 p.2.2 else 0
  refine ⟨W,fun p x => ?_,?_⟩
  · dsimp only [W]
    split
    · exact bound_top (reverse_faces ht) _ _ _ _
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
    {m : ℕ} (h : Ports B t e K) (hm : Fintype.card K = m) : Ports B t e (Fin m) := by
  obtain ⟨W,hW,kill⟩ := h
  let eq := Fintype.equivFinOfCardEq hm
  refine ⟨fun a => W (eq.symm a),fun a => hW _,fun f hf => kill f ?_⟩
  exact fun a => by simpa using hf (eq a)

theorem cheaper (t : Term w) (ht : Faces B t) (e : Label k → Label w) :
    Ports B t e (Fin (rows t k)) := by
  unfold rows
  rcases le_total (2^(2*t.v) : ℕ) (2^(2*(t.u+k))) with h|h
  · rw [min_eq_left h]
    exact reindex (across t ht e) (card_pair _)
  · rw [min_eq_right h]
    apply reindex (along t ht e)
    rw [Fintype.card_prod,card_pair,card_pair,← pow_add]
    congr 1
    omega

def reflect (x : Quad w) : Quad w := ((x.1.1,x.2.2),(x.2.1,x.1.2))

theorem reflect_involution : Function.Involutive (reflect (w := w)) := fun _ => rfl

theorem reverse_cut (t : Fin r → Term w) {C : ℕ}
    (h : Separates C (fun j => CylinderShop.flip (t j))) : Separates C t := by
  obtain ⟨f,hf,hz,hn⟩ := h
  let e : Quad w ≃ Quad w := (reflect_involution (w := w)).toPerm
  refine ⟨fun x => f (reflect x),fun x => hf _,fun j => ?_,?_⟩
  · rw [← e.sum_comp (fun x => f (reflect x) * read (t j) x)]
    refine Eq.trans (sum_congr rfl (fun x _ => ?_)) (hz j)
    change f x * (t j).contract x.1.1 x.2.2 x.2.1 x.1.2 =
      f x * (CylinderShop.flip (t j)).contract x.1.1 x.1.2 x.2.1 x.2.2
    rw [CylinderShop.flip_eq (t j) x.1.1 x.2.2 x.2.1 x.1.2]
  · rw [← e.sum_comp (fun x => f (reflect x) * target x)]
    have fixed (x : Quad w) : target (e x) = target x := by
      change target (reflect x) = target x
      simp only [reflect, target, eq_comm (a := x.2.2)]
    simp_rw [fixed]
    exact hn

def load (t : Term w) (s : ℕ) : ℕ :=
  min (2^(2*t.v + (2*w-s))) (2^(2*t.u+s))

theorem load_right (t : Term w) {s : ℕ} (hs : w ≤ s) (hu : s ≤ 2*w) :
    load t s = rows t (s-w) * 2^(2*w-s) := by
  unfold load rows
  rw [min_mul_of_nonneg _ _ (by positivity),← pow_add,← pow_add]
  rw [show 2*(t.u+(s-w))+(2*w-s) = 2*t.u+s by omega]

theorem load_left (t : Term w) {s : ℕ} (hs : s ≤ w) :
    load t s = rows (CylinderShop.flip t) (w-s) * 2^s := by
  unfold load rows
  rw [min_mul_of_nonneg _ _ (by positivity),← pow_add,← pow_add,min_comm]
  change min _ _ = min (2^(2*t.u+s)) (2^(2*(t.v+(w-s))+s))
  rw [show 2*(t.v+(w-s))+s = 2*t.v+(2*w-s) by omega]

theorem place {I Y : Type} [Fintype I] [Fintype Y] {H : ℤ} (hz : 0 ≤ H) (a : I → Y) (inj : Function.Injective a)
    (f : I → ℤ) (hf : ∀ x, |f x| ≤ H) :
    ∃ g : Y → ℤ, (∀ y, |g y| ≤ H) ∧
      ∀ F : Y → ℤ, ∑ y, g y * F y = ∑ x, f x * F (a x) := by
  refine ⟨fun y => ∑ x, if a x = y then f x else 0, fun y => ?_,fun F => ?_⟩
  · by_cases h : ∃ x, a x = y
    · obtain ⟨x,rfl⟩ := h
      simpa only [inj.eq_iff, sum_ite_eq', mem_univ, ite_true] using hf x
    · push Not at h
      simpa [h] using hz
  · simp only [sum_mul,ite_mul,zero_mul]
    rw [sum_comm]
    simp

def includeRow (e : Label k → Label w) (x : Rect w k) : Pair w := (x.1, e x.2)

theorem includeRow_inj {e : Label k → Label w} (he : Function.Injective e) :
    Function.Injective (includeRow e) :=
  fun _ _ h => Prod.ext (congrArg (fun x : Pair w => x.1) h)
    (he (congrArg (fun x : Pair w => x.2) h))

variable {I : Type} [Fintype I] {H b : ℕ}

/-- On any surviving set of rows the same integer left annihilator works
for all columns of all restricted matrices. -/
theorem left (hw : 0 < w) (e : Label k → Label w)
    (a : I → Rect w k) (ha : Function.Injective a) (hi : 0 < Fintype.card I)
    (t : Fin r → Term w) (ht : ∀ j, Faces B (t j))
    (hb : 0 < b) (bits : 2^b ≤ H+1)
    (room : (b + (2*w+k+2*B)) * (∑ j, rows (t j) k) ≤ b * Fintype.card I) :
    ∃ f : I → ℤ, (∀ x, |f x| ≤ (H : ℤ)) ∧
      (∀ j q, ∑ x, f x * read (t j) (includeRow e (a x),includeRow e q) = 0) ∧
      ∃ x, f x ≠ 0 := by
  choose W bound kill using fun j => cheaper (t j) (ht j) e
  let K := (j : Fin r) × Fin (rows (t j) k)
  have card : Fintype.card I ≤ 2^(w+k) := by
    simpa [Rect,Label,pow_add] using Fintype.card_le_of_injective a ha
  have cost (p : K) : ∑ x, |W p.1 p.2 (a x)| ≤ (2:ℤ)^(2*w+k+2*B) := by
    refine (sum_le_sum (s := univ) (fun x _ => bound p.1 p.2 (a x))).trans ?_
    rw [sum_const,card_univ,nsmul_eq_mul]
    calc
      _ ≤ 2^(w+k) * (2:ℤ)^(w + 2*B) :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast card) (by positivity)
      _ = _ := by rw [← pow_add,show w+k+(w+2*B) = 2*w+k+2*B by omega]
  have space : (b + (2*w+k+2*B))*Fintype.card K ≤ b*Fintype.card I := by
    simpa only [K,Fintype.card_sigma,Fintype.card_fin] using room
  obtain ⟨f,hf,ker,ne⟩ :=
    Box.kernel (fun (p : K) x => W p.1 p.2 (a x)) (by omega) hi hb bits cost space
  obtain ⟨g,_,hg⟩ := place (Int.natCast_nonneg H) a ha f hf
  refine ⟨f,hf,fun j q => ?_,ne⟩
  have u := kill j g (fun p => (hg (W j p)).trans (ker ⟨j,p⟩)) q
  rw [hg] at u
  exact u

/-- The test occupies a single column of an arbitrary surviving principal submatrix. -/
theorem principal (hw : 0 < w) (e : Label k → Label w)
    (a : I → Rect w k) (ha : Function.Injective a) (hi : 0 < Fintype.card I)
    (t : Fin r → Term w) (ht : ∀ j, Faces B (t j))
    (hb : 0 < b) (bits : 2^b ≤ H+1)
    (room : (b + (2*w+k+2*B)) * (∑ j, rows (t j) k) ≤ b * Fintype.card I) (he : Function.Injective e) :
    ∃ q : I, ∃ f : I → ℤ, (∀ x, |f x| ≤ (H : ℤ)) ∧
      (∀ j, ∑ x, f x * read (t j) (includeRow e (a x),includeRow e (a q)) = 0) ∧
      ∑ x, f x * target (includeRow e (a x),includeRow e (a q)) ≠ 0 := by
  obtain ⟨f,hf,kill,q,ne⟩ := left hw e a ha hi t ht hb bits room
  refine ⟨q,f,hf,fun j => kill j _,?_⟩
  have eq (x : I) : target (includeRow e (a x),includeRow e (a q)) =
      if x = q then 1 else 0 := by
    simp only [target,includeRow,he.eq_iff,← Prod.ext_iff,ha.eq_iff]
  simpa only [eq,mul_ite,mul_one,mul_zero,sum_ite_eq',mem_univ,ite_true] using ne

theorem rectangle (hw : 0 < w) (hk : k ≤ w) (t : Fin r → Term w)
    (ht : ∀ j, Faces B (t j)) (hb : 0 < b) (bits : 2^b ≤ 2^(C*w)+1)
    (room : (b + (2*w+k+2*B)) * (∑ j, rows (t j) k) ≤ b * 2^(w+k)) :
    Separates C t := by
  let e : Label k → Label w := Fin.castLE (Nat.pow_le_pow_right (by decide) hk)
  have he : Function.Injective e := by
    intro x y h
    exact Fin.ext (congrArg (fun z : Label w => z.val) h)
  have card : Fintype.card (Rect w k) = 2^(w+k) := by simp [Rect,Label,pow_add]
  obtain ⟨q,f,hf,kill,ne⟩ := principal hw e (id : Rect w k → _)
    Function.injective_id (by rw [card]; positivity) t ht hb bits (by rw [card]; exact room) he
  let l (x : Rect w k) : Quad w := (includeRow e x, includeRow e q)
  have hl : Function.Injective l := fun _ _ h => includeRow_inj he (congrArg Prod.fst h)
  obtain ⟨g,hg,pair⟩ := place (Int.natCast_nonneg _) l hl f hf
  refine ⟨g,fun x => ?_,fun j => (pair (read (t j))).trans (kill j),?_⟩
  · simpa only [Nat.cast_pow,Nat.cast_ofNat] using hg x
  · rw [pair]
    exact ne

end PrimeOrb.Rectangle
end
#print axioms PrimeOrb.Rectangle.left
#print axioms PrimeOrb.Rectangle.principal
#print axioms PrimeOrb.Rectangle.rectangle
