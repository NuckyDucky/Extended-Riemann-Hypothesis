import PrimeOrbRectangle29

/-!
# An ordered choice of the test column

Decide which target column to retain *after* the integer kernel vector
has been chosen. At its last active letter only earlier letters can
contribute. In the reflected contraction this saves the strict upper
triangle of all pairs of second letters. The other contraction is untouched.
-/
noncomputable section
open Finset Filter FieldTarget FieldTarget.CylinderTest FieldTarget.AxisTables
open OAI.NumberTheory.Transcendence.Tensor.Diagonal.Crossing
open scoped Classical
namespace PrimeOrb.Ordered
open Rectangle (Faces bits reverse_faces bound_top place reverse_cut)
set_option linter.concreteInstances false
set_option maxHeartbeats 1400000
set_option maxRecDepth 6500

variable {w k r B C : ℕ}

abbrev Rect (w k : ℕ) := Label w × Fin k
abbrev Steps (k : ℕ) := (d : Fin k) × Fin (d.val+1)
def earlier (x : Steps k) : Fin k := ⟨x.2.val,lt_of_le_of_lt (Nat.le_of_lt_succ x.2.isLt) x.1.isLt⟩
def tri (k : ℕ) := k*(k+1)/2

theorem twice (k : ℕ) : 2*(∑ i : Fin k, (i.val+1)) = k*(k+1) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Fin.sum_univ_castSucc, mul_add]
    simp only [Fin.val_castSucc,Fin.val_last,ih]
    ring

theorem card_steps (k : ℕ) : Fintype.card (Steps k) = tri k := by
  simp only [Steps, Fintype.card_sigma, Fintype.card_fin, tri]
  have := twice k
  omega

theorem twice_tri (k : ℕ) : 2*tri k = k*(k+1) := by
  unfold tri
  have := twice k
  omega

def rows (t : Term w) (k : ℕ) := min (2^(2*t.v)) (tri k * 2^(2*t.u))

def Ports (B : ℕ) (t : Term w) (e : Fin k → Label w) (K : Type) : Prop :=
  ∃ W : K → Rect w k → ℤ, (∀ a x, |W a x| ≤ 2^(w + 2*B)) ∧
    ∀ f : Rect w k → ℤ, (∀ a, ∑ x, f x * W a x = 0) →
    ∀ q : Rect w k, (∀ x, f x ≠ 0 → x.2 ≤ q.2) → ∑ x, f x * t.contract x.1 (e x.2) q.1 (e q.2) = 0

theorem across (t : Term w) (ht : Faces B t) (e : Fin k → Label w) :
    Ports B t e (Pair t.v) := by
  refine ⟨fun a x => CylinderShop.top t x.1 (e x.2) a.1 a.2,
    fun a x => bound_top ht _ _ _ _,?_⟩
  intro f hf q _
  simp only [CylinderShop.trace_split,mul_sum]
  rw [sum_comm]
  apply sum_eq_zero
  intro a _
  simp_rw [← mul_assoc]
  rw [← sum_mul,hf a,zero_mul]

theorem along (t : Term w) (ht : Faces B t) (e : Fin k → Label w) :
    Ports B t e (Steps k × Pair t.u) := by
  let W (p : Steps k × Pair t.u) (x : Rect w k) :=
    if x.2 = earlier p.1 then
      CylinderShop.top (CylinderShop.flip t) x.1 (e p.1.1) p.2.1 p.2.2 else 0
  refine ⟨W,fun p x => ?_,?_⟩
  · dsimp only [W]
    split
    · exact bound_top (reverse_faces ht) _ _ _ _
    · simp
  intro f hf q last
  rw [Fintype.sum_prod_type,sum_comm]
  apply sum_eq_zero
  intro b _
  by_cases le : b ≤ q.2
  case neg =>
    exact sum_eq_zero fun x _ => by rw [show f (x,b) = 0 from
      Classical.byContradiction fun ne => le (last (x,b) ne), zero_mul]
  simp_rw [← CylinderShop.flip_eq t _ (e b) q.1 (e q.2),CylinderShop.trace_split,mul_sum]
  rw [sum_comm]
  apply sum_eq_zero
  intro a _
  simp_rw [← mul_assoc]
  rw [← sum_mul]
  let p : Steps k := ⟨q.2,⟨b.val,Nat.lt_succ_of_le le⟩⟩
  have ep : earlier p = b := rfl
  have h := hf (p,a)
  rw [Fintype.sum_prod_type] at h
  simp only [W, ep, mul_ite, mul_zero, sum_ite_eq', mem_univ, ite_true] at h
  change (∑ x, f (x,b) * CylinderShop.top (CylinderShop.flip t) x (e q.2) a.1 a.2) = 0 at h
  rw [h,zero_mul]

theorem reindex {t : Term w} {e : Fin k → Label w} {K : Type} [Fintype K]
    {m : ℕ} (h : Ports B t e K) (hm : Fintype.card K = m) : Ports B t e (Fin m) := by
  obtain ⟨W,hW,kill⟩ := h
  let eq := Fintype.equivFinOfCardEq hm
  refine ⟨fun a => W (eq.symm a),fun a => hW _,fun f hf => kill f ?_⟩
  exact fun a => by simpa using hf (eq a)

theorem cheaper (t : Term w) (ht : Faces B t) (e : Fin k → Label w) :
    Ports B t e (Fin (rows t k)) := by
  unfold rows
  rcases le_total (2^(2*t.v) : ℕ) (tri k * 2^(2*t.u)) with h|h
  · rw [min_eq_left h]
    exact reindex (across t ht e) (card_pair _)
  · rw [min_eq_right h]
    apply reindex (along t ht e)
    rw [Fintype.card_prod,card_pair,card_steps]

def includeRow (e : Fin k → Label w) (x : Rect w k) : Pair w := (x.1, e x.2)

theorem includeRow_inj {e : Fin k → Label w} (he : Function.Injective e) :
    Function.Injective (includeRow e) :=
  fun _ _ h => Prod.ext (congrArg (fun x : Pair w => x.1) h)
    (he (congrArg (fun x : Pair w => x.2) h))

variable {I : Type} [Fintype I] {H b : ℕ}

/-- The row set can already be restricted. Choose its last surviving
second coordinate after the collision, then pair at that same row. -/
theorem principal (hw : 0 < w) (hk : k ≤ 2^w) (e : Fin k → Label w)
    (a : I → Rect w k) (ha : Function.Injective a) (hi : 0 < Fintype.card I)
    (t : Fin r → Term w) (ht : ∀ j, Faces B (t j))
    (hb : 0 < b) (bits : 2^b ≤ H+1)
    (room : (b + (3*w+2*B)) * (∑ j, rows (t j) k) ≤ b * Fintype.card I) (he : Function.Injective e) :
    ∃ q : I, ∃ f : I → ℤ, (∀ x, |f x| ≤ (H : ℤ)) ∧
      (∀ j, ∑ x, f x * read (t j) (includeRow e (a x),includeRow e (a q)) = 0) ∧
      ∑ x, f x * target (includeRow e (a x),includeRow e (a q)) ≠ 0 := by
  choose W bound kill using fun j => cheaper (t j) (ht j) e
  let K := (j : Fin r) × Fin (rows (t j) k)
  have card : Fintype.card I ≤ 2^(2*w) := by
    refine (Fintype.card_le_of_injective a ha).trans ?_
    simp only [Rect,Label,Fintype.card_prod,Fintype.card_fin, two_mul,pow_add]
    exact Nat.mul_le_mul_left _ hk
  have cost (p : K) : ∑ x, |W p.1 p.2 (a x)| ≤ (2:ℤ)^(3*w+2*B) := by
    refine (sum_le_sum (s := univ) (fun x _ => bound p.1 p.2 (a x))).trans ?_
    rw [sum_const,card_univ,nsmul_eq_mul]
    calc
      _ ≤ 2^(2*w) * (2:ℤ)^(w + 2*B) :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast card) (by positivity)
      _ = _ := by rw [← pow_add,show 2*w+(w+2*B) = 3*w+2*B by omega]
  have space : (b + (3*w+2*B))*Fintype.card K ≤ b*Fintype.card I := by
    simpa only [K,Fintype.card_sigma,Fintype.card_fin] using room
  obtain ⟨f,hf,ker,ne⟩ :=
    Box.kernel (fun (p : K) x => W p.1 p.2 (a x)) (by omega) hi hb bits cost space
  obtain ⟨g,_,hg⟩ := place (Int.natCast_nonneg H) a ha f hf
  let A := univ.filter (fun i => f i ≠ 0)
  have hA : A.Nonempty := by
    obtain ⟨x,hx⟩ := ne
    exact ⟨x,mem_filter.mpr ⟨mem_univ _,hx⟩⟩
  obtain ⟨q,hq,last⟩ := exists_max_image A (fun i => (a i).2) hA
  have nz : f q ≠ 0 := (mem_filter.mp hq).2
  have high : ∀ y, g y ≠ 0 → y.2 ≤ (a q).2 := by
    intro y gy
    by_contra late
    have z := hg (fun x => if x = y then 1 else 0)
    simp only [mul_ite,mul_one,mul_zero,sum_ite_eq',mem_univ,ite_true] at z
    apply gy
    rw [z]
    refine sum_eq_zero fun i _ => ?_
    split
    next h =>
      apply Classical.byContradiction
      intro hne
      exact late (h ▸ last i (mem_filter.mpr ⟨mem_univ _,hne⟩))
    next => rfl
  refine ⟨q,f,hf,fun j => ?_,?_⟩
  · have u := kill j g (fun p => (hg (W j p)).trans (ker ⟨j,p⟩)) (a q) high
    rw [hg] at u
    exact u
  · have eq (x : I) : target (includeRow e (a x),includeRow e (a q)) =
        if x = q then 1 else 0 := by
      simp only [target,includeRow,he.eq_iff,← Prod.ext_iff,ha.eq_iff]
    simpa only [eq,mul_ite,mul_one,mul_zero,sum_ite_eq',mem_univ,ite_true] using nz

theorem rectangle (hw : 0 < w) (hk : k ≤ 2^w) (hk0 : 0 < k) (t : Fin r → Term w)
    (ht : ∀ j, Faces B (t j)) (hb : 0 < b) (bits : 2^b ≤ 2^(C*w)+1)
    (room : (b + (3*w+2*B)) * (∑ j, rows (t j) k) ≤ b * (2^w*k)) :
    Separates C t := by
  let e : Fin k → Label w := Fin.castLE hk
  have he : Function.Injective e := by
    intro x y h
    exact Fin.ext (congrArg (fun z : Label w => z.val) h)
  have card : Fintype.card (Rect w k) = (2^w*k) := by simp [Rect,Label]
  obtain ⟨q,f,hf,kill,ne⟩ := principal hw hk e (id : Rect w k → _)
    Function.injective_id (by rw [card]; positivity) t ht hb bits (by rw [card]; exact room) he
  let l (x : Rect w k) : Quad w := (includeRow e x, includeRow e q)
  have hl : Function.Injective l := fun _ _ h => includeRow_inj he (congrArg Prod.fst h)
  obtain ⟨g,hg,pair⟩ := place (Int.natCast_nonneg _) l hl f hf
  refine ⟨g,fun x => ?_,fun j => (pair (read (t j))).trans (kill j),?_⟩
  · simpa only [Nat.cast_pow,Nat.cast_ofNat] using hg x
  · rw [pair]
    exact ne

theorem binary (hw : 0 < w) (hk : k ≤ 2^w) (hk0 : 0 < k)
    (t : Fin r → Term w) (ht : ∀ j, Binary (t j)) (hc : 0 < C)
    (room : (C+3) * (∑ j, rows (t j) k) ≤ C * (2^w*k)) : Separates C t := by
  apply rectangle hw hk hk0 t (fun j => bits (ht j)) (Nat.mul_pos hc hw) (Nat.le_succ _)
  rw [mul_zero,add_zero,← add_mul,mul_right_comm (C+3),mul_right_comm C w]
  exact Nat.mul_le_mul_right w room

end PrimeOrb.Ordered
end
#print axioms PrimeOrb.Ordered.card_steps
#print axioms PrimeOrb.Ordered.along
#print axioms PrimeOrb.Ordered.principal
#print axioms PrimeOrb.Ordered.binary
